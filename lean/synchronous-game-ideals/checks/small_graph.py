"""A 99-vertex graph with I^h != I^c for 3-colouring. Exact arithmetic (Fractions) over R[e]/(e^2), dimension 8."""
import json,sys
from fractions import Fraction as F
import itertools
n0=8
def mat(a): return tuple(tuple(F(x) for x in r) for r in a)
def mm(A,B): return tuple(tuple(sum(x*y for x,y in zip(r,c) if x and y) or F(0) for c in zip(*B)) for r in A)
def lin(A,B,s): return tuple(tuple(x+s*y for x,y in zip(r,q)) for r,q in zip(A,B))
def kr(A,B): return tuple(tuple(x*y for x in r for y in q) for r in A for q in B)
O=mat([[0]*8]*8);I8=mat([[int(i==j) for j in range(8)] for i in range(8)])
class D:
    def __init__(s,a,b=O): s.a,s.b=a,b
    def __mul__(s,o): return D(mm(s.a,o.a),lin(mm(s.a,o.b),mm(s.b,o.a),1))
    def __add__(s,o): return D(lin(s.a,o.a,1),lin(s.b,o.b,1))
    def __sub__(s,o): return D(lin(s.a,o.a,-1),lin(s.b,o.b,-1))
    def __eq__(s,o): return s.a==o.a and s.b==o.b
one,zero=D(I8),D(O); h=F(1,2)
i2=mat([[1,0],[0,1]]);X=mat([[0,1],[1,0]]);Z=mat([[1,0],[0,-1]]);o2=mat([[0,0],[0,0]])
def ten(a,b,c): return kr(kr(a,b),c)
def plus(m): return D(tuple(tuple(h*x for x in r) for r in lin(I8,m.a,1)),tuple(tuple(h*x for x in r) for r in m.b))
def inv(p): return p+p-one
iv={'X1':D(ten(i2,X,i2)),'Z1':D(ten(i2,Z,i2)),'X2':D(ten(i2,i2,X)),'Z2':D(ten(i2,i2,Z))}
iv['XX']=iv['X1']*iv['X2'];iv['ZZ']=iv['Z1']*iv['Z2'];iv['XZ']=iv['X1']*iv['Z2'];iv['ZX']=iv['Z1']*iv['X2'];iv['YY']=iv['XZ']*iv['ZX']
val={k:plus(m) for k,m in iv.items()}
def setup(ehat):
    "ehat: the projection e on the first factor; f = diag(1,0)"
    val['b']=D(ten(mat([[1,0],[0,0]]),i2,i2)); val['P']=ehat*val['X1']
    val['g']=val['b']*(one-val['Z1']); Dg=one-val['g']-val['g']; val['x']=plus(Dg*iv['X2'])
    zp,zm=val['Z2'],one-val['Z2']; val['d']=val['P']*zp+Dg*val['P']*Dg*zm; val['t']=val['P']*zm
eD=D(ten(mat([[1,0],[0,0]]),i2,i2),ten(mat([[0,h],[h,0]]),i2,i2))
setup(eD)
row=[];nm=[];E=set();S={}
def lit(l): return one-val[l[1:]] if l[0]=='-' else val[l]
def neg(l): return l[1:] if l[0]=='-' else '-'+l
def ed(a,b): assert a!=b; E.add((min(a,b),max(a,b)))
def vx(name,r): row.append(r);nm.append(name);return len(row)-1
for i in range(3): vx(f't{i}',[one if c==i else zero for c in range(3)])
for i in range(3): ed(i,(i+1)%3)
def s(i,l):                      # prism of the literal l: colour i+1 -> l, i-1 -> 1-l
    i%=3
    if l not in S:
        S[l]=[]
        for k in range(3):
            r=[zero]*3; r[(k+1)%3]=lit(l); r[(k-1)%3]=one-lit(l); S[l].append(vx(f's{k}({l})',r))
        for k in range(3): ed(S[l][k],k); ed(S[l][k],S[l][(k+1)%3])
        if neg(l) in S: ed(S[l][0],S[neg(l)][0])
    return S[l][i]
J=1
def et(u,v,c=None):              # y=(uv at J-1, 1-u at J, u(1-v) at J+1): u,v commute; if c: uv<=c, u(1-v)<=1-c
    r=[None]*3; r[J-1]=lit(u)*lit(v); r[J]=one-lit(u); r[J+1]=lit(u)*lit(neg(v))
    y=vx(f'y({u},{v},{c})',r); ed(y,s(J+1,neg(u))); ed(y,s(J-1,u)); ed(y,s(J,v))
    if c: ed(y,s(J,c))
def xnor(u,v,c): et(u,v,c); et(neg(u),v,neg(c))      # c = u*v as involutions
def le(q,p): ed(s(0,p),s(1,q))                        # q <= p
def build():
    xnor('X2','X1','XX');xnor('Z2','ZZ','Z1');xnor('XZ','ZX','YY');xnor('Z2','X1','XZ');xnor('X2','ZX','Z1');xnor('XX','ZZ','-YY')
    et('b','X1'); et('-Z1','b','g'); le('g','-Z1')       # g = b+ Z1-
    et('Z2','g'); xnor('-g','X2','x')                    # x = (1-2g) X2
    le('P','X1'); et('X2','P')
    et('Z2','P','d'); et('-Z2','P','t'); le('t','-d'); et('x','d')
build()
def check():
    z=lambda a,b:a*b==zero and b*a==zero
    bad=[]
    for k,r in enumerate(row):
        assert r[0]+r[1]+r[2]==one
        for c in range(3):
            assert tuple(zip(*r[c].a))==r[c].a and tuple(zip(*r[c].b))==r[c].b and r[c]*r[c]==r[c] and z(r[c],r[c-1]),nm[k]
    return [(nm[a],nm[b]) for a,b in sorted(E) if not all(z(row[a][c],row[b][c]) for c in range(3))]
assert check()==[]
u,v=S['P'][0],S['b'][0]; q=row[u][1]*row[v][2]; assert not q==zero and q.a==O
deg=[sum(a==k or b==k for a,b in E) for k in range(len(row))]
print('vertices',len(row),'edges',len(E),'max degree',max(deg),'| quantum 3-colouring over R[e]/(e^2) in dim 8 OK; p_{u,1}p_{v,2} = e*(nonzero), u,v =',u,v,nm[u],nm[v])
json.dump({'vertices':len(row),'edges':sorted(E),'u':u,'v':v,'names':nm},open('small_graph.json','w'))
# controls: e = f (Hilbert representation) is a colouring; a genuine rotated projection e breaks edges
def redo(e):
    global row,nm,E,S; setup(e); row,nm,E,S=[],[],set(),{}
    for i in range(3): vx(f't{i}',[one if c==i else zero for c in range(3)])
    for i in range(3): ed(i,(i+1)%3)
    build(); return check()
assert redo(D(ten(mat([[1,0],[0,0]]),i2,i2)))==[]; print('control e=f: honest quantum 3-colouring in dimension 8, product 0')
c,t=F(16,25),F(12,25); print('control e = rotated real projection: failing edges',redo(D(ten(mat([[c,t],[t,1-c]]),i2,i2))))
