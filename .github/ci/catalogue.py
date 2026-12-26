"""Check the public catalogue, entry navigation, and local link destinations."""
import hashlib
import os
from pathlib import Path
import re
from urllib.parse import urlsplit, unquote
from markdown_it import MarkdownIt

MD = MarkdownIt("commonmark", {"html": True}).enable("table")
SECTIONS = ["Question", "Answer", "Proof idea", "Prior work", "Lean verification", "Credits and history"]
ENTRY = re.compile(r"^\*\*(\[[^\]]+\]\(results/([a-z0-9-]+)/\))\*\*\s*·\s*(.+)<br>$",re.M)

def READ(p):
    return p.read_text(encoding="utf-8-sig")

def targets(body):
    for tok in MD.parse(body):
        for part in tok.children or ():
            if part.type in ("link_open","image"):
                yield part.attrGet("href" if part.type=="link_open" else "src")

def proof_index(home):
    entries = ENTRY.findall(home)
    if not entries:
        raise ValueError("The home page has no standard entries. Check the entry markup.")
    rows = ["# Proof index","","[All results](README.md) · [Verification guide](docs/verification.md)","",
            "<!-- Generated from README.md. Edit the homepage and regenerate. -->","",
            "| Result | Proofs and references |","| --- | --- |"]
    for title,slug,resources in entries:
        groups = [[],[],[]]
        for label,url in re.findall(r"\[([^\]]+)\]\(([^ )]+)\)",resources):
            if url.startswith(f"lean/{slug}/") and re.search(r"\.lean#L\d+$",url):
                group=0
            elif url.startswith(f"results/{slug}/paper/") and url.endswith(".pdf"):
                group=1
            elif url.startswith("https://lefttosolve.com/"):
                group=2
            else:
                raise ValueError(f"{slug} has an unexpected proof link {url}")
            groups[group].append(f"[{label}]({url})")
        if not groups[0]:
            raise ValueError(f"{slug} needs a direct Lean declaration")
        rows.append("| "+title+" | "+" · ".join(link for group in groups for link in group)+" |")
    return "\n".join(rows)+"\n"

def local_link(root, page, url):
    u=urlsplit(url)
    if u.scheme or u.netloc:
        if u.scheme!="https" or not u.netloc:
            raise ValueError(f"Unexpected URL {url}")
        return
    rel=unquote(u.path)
    requested=Path(os.path.abspath(page.parent/rel if rel else page))
    dest=requested.resolve()
    if not dest.is_relative_to(root) or not dest.exists():
        raise ValueError(f"Missing or outside release: {url}")
    if str(requested) != str(dest):
        raise ValueError(f"Check path spelling or redirection: {url}")
    if dest.is_dir():
        if not u.fragment:
            return
        dest=dest/"README.md"
    if u.fragment and dest.suffix==".lean":
        m=re.fullmatch(r"L(\d+)(?:-L(\d+))?",u.fragment)
        lines=READ(dest).splitlines()
        if not m or not 1<=int(m[1])<=int(m[2] or m[1])<=len(lines):
            raise ValueError(f"Bad line anchor: {url}")
        if page==root/"README.md" and not re.search(r'\b(?:theorem|lemma)\b',lines[int(m[1])-1]):
            raise ValueError(f"Homepage link misses declaration: {url}")
    if u.fragment and dest.suffix==".md":
        anchors={re.sub(r"[^\w -]","",h.lower()).replace(" ","-")
                 for h in re.findall(r"^#+ (.+)$",READ(dest),re.M)}
        if unquote(u.fragment) not in anchors:
            raise ValueError(f"Check heading anchor: {url}")

def check_navigation(slug, intro, question, entry):
    """Keep the homepage, resources and section shortcuts in sync."""
    title, resources = entry
    expected_title = title.split('](')[0][1:]
    if re.findall(r'^# (.+)$', intro, re.M) != [expected_title]:
        yield f"{slug}: title differs from homepage"
    parts = re.split(r'\n\s*\n', intro.strip())
    if len(parts) < 3:
        yield f"{slug}: missing resources or section shortcuts"
        return
    bar, toc = parts[-2:]
    anchors = ['#'+name.lower().replace(' ','-') for name in SECTIONS]
    if list(targets(toc)) != anchors:
        yield f"{slug}: include all six section shortcuts in order"
    links = list(targets(bar))
    if not links or not links[0].startswith('https://') or links[0] not in targets(question):
        yield f"{slug}: start the resource bar with a source cited in Question"
    pdfs = [url.removeprefix(f'results/{slug}/') for url in targets(resources) if url.endswith('.pdf')]
    proofs = ['../../'+url for url in targets(resources) if url.startswith('lean/')]
    if links[1:-1] != pdfs + proofs:
        yield f"{slug}: match the PDF and Lean links on the homepage"
    verification = {f'../../lean/{slug}/verification.txt', '#lean-verification'}
    verification.update(url for url in targets(resources) if url.startswith('https://lefttosolve.com/'))
    if not links or links[-1] not in verification:
        yield f"{slug}: end the resource bar with verification"

def check(root):
    root=root.resolve(strict=True)
    errors=[]
    count=0
    home=READ(root/"README.md")
    primary = {s:(title,resources) for title,s,resources in ENTRY.findall(home)}
    catalogue=READ(root/"CONTENTS.md")
    folders=lambda name: {f.name for f in (root/name).iterdir() if f.is_dir() and not f.name.startswith('.')}
    slugs=folders("results")
    if slugs!=folders("lean"):
        errors.append("Result and Lean directories disagree")
    catalogues=[("CONTENTS",catalogue)]
    for name,body in catalogues:
        links=re.findall(r"\]\(results/([^/) ]+)/\)",body)
        if sorted(links)!=sorted(slugs):
            errors.append(f"{name} must link every result exactly once")
    if sorted(s for _,s,_ in ENTRY.findall(home))!=sorted(slugs):
        errors.append("Homepage needs one standard entry per slug.")
    if catalogue!=proof_index(home):
        errors.append("Regenerate CONTENTS.md from the homepage")
    pages=[root/"README.md",root/"CONTENTS.md",*sorted((root/"docs").rglob("*.md"))]
    for slug in sorted(slugs):
        folder=root/"results"/slug
        pages.extend([folder/"README.md",*(root/"lean"/slug).glob("README.md")])
        if not (folder/"README.md").is_file():
            errors.append(f"{slug}: missing result page")
            continue
        doc=READ(folder/"README.md")
        if re.findall(r"^## (.+)$",doc,re.M)!=SECTIONS or len(re.findall(r"^# .+$",doc,re.M))!=1:
            errors.append(f"{slug}: missing or reordered title or sections")
        blocks=re.split(r"^## .+$",doc,flags=re.M)
        if slug in primary and len(blocks)>1:
            errors.extend(check_navigation(slug,blocks[0],blocks[1],primary[slug]))
        if any(not b.strip() for b in blocks) or re.search(r"\{\{[^}]+\}\}|\bTODO\b",doc):
            errors.append(f"{slug}: empty section or placeholder")
        if len(blocks)>1 and not any(link.startswith("https://") for link in targets(blocks[1])):
            errors.append(f"{slug}: link the original question")
        if len(blocks)>5 and (not re.search(rf"\]\(\.\./\.\./lean/{re.escape(slug)}/[^)]+\.lean#L\d+\)",blocks[5])
                              or "\x60\x60\x60" not in blocks[5]):
            errors.append(f"{slug}: supply a declaration link and reproduction commands")
        paper=folder/"paper"
        for ext in (".pdf",".tex"):
            files=list(paper.glob("*"+ext))
            if len(files)!=1 or "paper/"+files[0].name not in set(targets(doc)):
                errors.append(f"{slug}: expected one linked {ext} under paper/")
        if not (paper/"literature-links.jsonl").is_file():
            errors.append(f"{slug}: missing paper-to-Lean map")
        for pdf in paper.glob("*.pdf"):
            print(f"{slug}: {pdf.name} SHA256 {hashlib.sha256(pdf.read_bytes()).hexdigest()}")
    for path in pages:
        if not path.is_file():
            continue
        src=READ(path)
        key=path.relative_to(root).as_posix()
        if path==root/"README.md" or path.parent.name in slugs:
            for i,line in enumerate(src.splitlines(),1):
                if re.search(r"\\[()\[\]]",line) or line.count("$")%2 or re.search(r"\[[^\]]*\$[^\]]*\]\(",line):
                    errors.append(f"{key}:{i}: check math delimiters")
        for url in targets(src):
            count+=1
            try:
                local_link(root,path,url)
            except (ValueError, FileNotFoundError) as exc:
                errors.append(f"{key}: {exc}")
    print(f"{len(slugs)} entries, {count} link occurrences")
    return errors
