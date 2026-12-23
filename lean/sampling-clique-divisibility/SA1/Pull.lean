import SA1.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

namespace SA1

/-- All residues modulo `N * m` that reduce into `J` modulo `N`. -/
def pull {N : ℕ} [NeZero N] (m : ℕ) [NeZero m] (J : Finset (ZMod N)) : Finset (ZMod (N * m)) :=
  Finset.univ.filter fun a => (ZMod.castHom (dvd_mul_right N m) (ZMod N)) a ∈ J

namespace Pull_idem_pull

private def pack {N m : ℕ} (b : ZMod N) (l : ℕ) : ZMod (N * m) :=
  ((b.val + N * l : ℕ) : ZMod (N * m))

private theorem reduce_pack {N m : ℕ} [NeZero N] (b : ZMod N) (l : ℕ) :
    ZMod.castHom (dvd_mul_right N m) (ZMod N) (pack (m := m) b l) = b := by
  unfold pack
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

private theorem pack_lt {N m : ℕ} [NeZero N] (b : ZMod N) {l : ℕ} (hl : l < m) :
    b.val + N * l < N * m := by
  calc
    b.val + N * l < N * (l + 1) := by
      rw [Nat.mul_succ]
      have hb := ZMod.val_lt b
      omega
    _ ≤ N * m := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hl)

private theorem cancel_mul {N x y : ℕ} (hN : 0 < N) (h : N * x = N * y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact (ne_of_lt (Nat.mul_lt_mul_of_pos_left hxy hN) h).elim
  · exact hxy
  · exact (ne_of_lt (Nat.mul_lt_mul_of_pos_left hyx hN) h.symm).elim

private theorem sum_pull {N : ℕ} [NeZero N] (m : ℕ) [NeZero m]
    (J : Finset (ZMod N)) (f : ZMod (N * m) → ℂ) :
    (∑ a ∈ pull m J, f a) = ∑ b ∈ J, ∑ l ∈ Finset.range m, f (pack b l) := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  calc
    (∑ a ∈ pull m J, f a) =
        ∑ p ∈ J ×ˢ Finset.range m, f (pack p.1 p.2) := by
      symm
      refine Finset.sum_bij (fun p _ => pack p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hb := (Finset.mem_product.mp hp).1
        simpa only [pull, Finset.mem_filter, Finset.mem_univ, true_and, reduce_pack]
          using hb
      · intro p hp q hq he
        have hb : p.1 = q.1 := by
          simpa only [reduce_pack] using
            congrArg (fun a : ZMod (N * m) =>
              ZMod.castHom (dvd_mul_right N m) (ZMod N) a) he
        have hp' := pack_lt p.1 (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
        have hq' := pack_lt q.1 (Finset.mem_range.mp (Finset.mem_product.mp hq).2)
        have hv := congrArg (fun a : ZMod (N * m) => a.val) he
        change
          (((p.1.val + N * p.2 : ℕ) : ZMod (N * m))).val =
            (((q.1.val + N * q.2 : ℕ) : ZMod (N * m))).val at hv
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hp', Nat.mod_eq_of_lt hq'] at hv
        rw [hb] at hv
        exact Prod.ext hb (cancel_mul hN (Nat.add_left_cancel hv))
      · intro a ha
        let b : ZMod N := ((a.val % N : ℕ) : ZMod N)
        have hbval : b.val = a.val % N := by
          change (((a.val % N : ℕ) : ZMod N)).val = a.val % N
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
        have hpa : pack (m := m) b (a.val / N) = a := by
          unfold pack
          rw [hbval, Nat.mod_add_div, ZMod.natCast_zmod_val]
        have haJ : ZMod.castHom (dvd_mul_right N m) (ZMod N) a ∈ J := by
          simpa only [pull, Finset.mem_filter, Finset.mem_univ, true_and] using ha
        have hbJ : b ∈ J := by
          rw [← hpa, reduce_pack] at haJ
          exact haJ
        have hl : a.val / N < m := (Nat.div_lt_iff_lt_mul hN).2 (by
          simpa only [Nat.mul_comm m N] using ZMod.val_lt a)
        exact ⟨(b, a.val / N), Finset.mem_product.mpr ⟨hbJ, Finset.mem_range.mpr hl⟩, hpa⟩
      · intro p hp
        rfl
    _ = _ := by rw [Finset.sum_product]

private theorem char_nat_pow {k : ℕ} [NeZero k] (j : ℕ) :
    ZMod.stdAddChar (j : ZMod k) = ZMod.stdAddChar (1 : ZMod k) ^ j := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

private theorem char_nat_exp {k : ℕ} [NeZero k] (j : ℕ) :
    ZMod.stdAddChar (j : ZMod k) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (k : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

end Pull_idem_pull

theorem idem_pull {N : ℕ} [NeZero N] (m : ℕ) [NeZero m] (J : Finset (ZMod N)) (t : ZMod (N * m)) :
    idem (pull m J) t = if m ∣ t.val then idem J ((t.val / m : ℕ) : ZMod N) else 0 := by
  classical
  open Pull_idem_pull in
  let η : ℂ := ZMod.stdAddChar (1 : ZMod (N * m))
  have hη : IsPrimitiveRoot η (N * m) := by
    have he : η = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((N * m : ℕ) : ℂ)) := by
      simpa only [η, Nat.cast_one, mul_one] using (char_nat_exp (k := N * m) 1)
    rw [he]
    exact Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
  have hsplit (b : ZMod N) (l : ℕ) :
      ZMod.stdAddChar (pack (m := m) b l * t) =
        η ^ (b.val * t.val) * (η ^ (N * t.val)) ^ l := by
    calc
      _ = ZMod.stdAddChar ((((b.val + N * l) * t.val : ℕ) : ZMod (N * m))) := by
        simp only [pack, Nat.cast_mul, ZMod.natCast_zmod_val]
      _ = _ := by
        rw [char_nat_pow]
        change η ^ ((b.val + N * l) * t.val) = _
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
  have hsum :
      (∑ a ∈ pull m J, ZMod.stdAddChar (a * t)) =
        ∑ b ∈ J, η ^ (b.val * t.val) * (∑ l ∈ Finset.range m, (η ^ (N * t.val)) ^ l) := by
    rw [sum_pull]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => hsplit b l)
  by_cases h : m ∣ t.val
  · have ht : m * (t.val / m) = t.val := by
      simpa only [Nat.mod_eq_zero_of_dvd h, zero_add] using (Nat.mod_add_div t.val m)
    have hbase : η ^ (N * t.val) = 1 :=
      (hη.pow_eq_one_iff_dvd _).2 ⟨t.val / m, by rw [Nat.mul_assoc, ht]⟩
    have hg : (∑ l ∈ Finset.range m, (η ^ (N * t.val)) ^ l) = (m : ℂ) := by
      simp [hbase, nsmul_eq_mul]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hscaled (b : ZMod N) :
        η ^ (b.val * t.val) = ZMod.stdAddChar (b * ((t.val / m : ℕ) : ZMod N)) := by
      calc
        _ = ZMod.stdAddChar (((b.val * t.val : ℕ) : ZMod (N * m))) :=
          (char_nat_pow (k := N * m) _).symm
        _ = ZMod.stdAddChar (((b.val * (t.val / m) : ℕ) : ZMod N)) := by
          rw [char_nat_exp, char_nat_exp]
          congr 1
          rw [congrArg (fun x : ℕ => b.val * x) ht.symm]
          simp only [Nat.cast_mul]
          field_simp [hNc, hmc] <;> ring
        _ = _ := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [if_pos h]
    unfold idem
    rw [hsum]
    simp only [hg, hscaled]
    rw [← Finset.sum_mul, Nat.cast_mul]
    field_simp [hNc, hmc] <;> ring
  · have hbase : η ^ (N * t.val) ≠ 1 := by
      intro he
      obtain ⟨c, hc⟩ := (hη.pow_eq_one_iff_dvd _).1 he
      refine h ⟨c, cancel_mul (Nat.pos_of_ne_zero (NeZero.ne N)) ?_⟩
      simpa only [Nat.mul_assoc] using hc
    have hm1 : (η ^ (N * t.val)) ^ m = 1 := by
      rw [← pow_mul]
      exact (hη.pow_eq_one_iff_dvd _).2 ⟨t.val, by ring⟩
    have hg : (∑ l ∈ Finset.range m, (η ^ (N * t.val)) ^ l) = 0 := by
      rw [geom_sum_eq hbase m, hm1, sub_self, zero_div]
    rw [if_neg h]
    unfold idem
    rw [hsum, hg]
    simp

namespace Pull_pull_card_le

private theorem quotient_lt {N : ℕ} [NeZero N] (m : ℕ) [NeZero m]
    (x : ZMod (N * m)) : x.val / m < N :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).2 (ZMod.val_lt x)

private theorem quotient_inj {N : ℕ} [NeZero N] (m : ℕ) [NeZero m]
    {x y : ZMod (N * m)} (hr : x.val % m = y.val % m)
    (hq : ((x.val / m : ℕ) : ZMod N) = ((y.val / m : ℕ) : ZMod N)) : x = y := by
  have hq' := congrArg (fun z : ZMod N => z.val) hq
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (quotient_lt m x),
    Nat.mod_eq_of_lt (quotient_lt m y)] at hq'
  apply ZMod.val_injective (N * m)
  calc
    x.val = x.val % m + m * (x.val / m) := (Nat.mod_add_div x.val m).symm
    _ = y.val % m + m * (y.val / m) := by rw [hr, hq']
    _ = y.val := Nat.mod_add_div y.val m

private theorem quotient_sub {N : ℕ} [NeZero N] (m : ℕ) [NeZero m]
    {x y : ZMod (N * m)} (hr : x.val % m = y.val % m) :
    (m ∣ (x - y).val) ∧
      (((x - y).val / m : ℕ) : ZMod N) =
        ((x.val / m : ℕ) : ZMod N) - ((y.val / m : ℕ) : ZMod N) := by
  let a := x.val / m
  let b := y.val / m
  let k := if b ≤ a then 0 else N
  let d := a + k - b
  have ha : a < N := quotient_lt m x
  have hb : b < N := quotient_lt m y
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hba : b ≤ a + k := by
    dsimp only [k]
    split <;> (clear_value a b; omega)
  have hdb : d + b = a + k := Nat.sub_add_cancel hba
  have hd : d < N := by
    dsimp only [d, k]
    split <;> (clear_value a b; omega)
  have hx : a * m + x.val % m = x.val := by
    rw [Nat.add_comm, Nat.mul_comm a m]
    exact Nat.mod_add_div x.val m
  have hy : b * m + y.val % m = y.val := by
    rw [Nat.add_comm, Nat.mul_comm b m]
    exact Nat.mod_add_div y.val m
  have hnat : d * m + y.val = x.val + k * m := calc
    d * m + y.val = d * m + (b * m + y.val % m) :=
      congrArg (fun z : ℕ => d * m + z) hy.symm
    _ = (d + b) * m + x.val % m := by
      rw [← hr, Nat.add_mul, Nat.add_assoc]
    _ = (a * m + x.val % m) + k * m := by
      rw [hdb, Nat.add_mul]
      ac_rfl
    _ = x.val + k * m := congrArg (fun z : ℕ => z + k * m) hx
  have hk : ((k * m : ℕ) : ZMod (N * m)) = 0 := by
    by_cases h : b ≤ a
    · simp only [k, if_pos h, Nat.zero_mul, Nat.cast_zero]
    · simpa only [k, if_neg h] using ZMod.natCast_self (N * m)
  have hc := congrArg (fun z : ℕ => (z : ZMod (N * m))) hnat
  simp only [Nat.cast_add, ZMod.natCast_zmod_val, hk, add_zero] at hc
  have hdcast : ((d * m : ℕ) : ZMod (N * m)) = x - y :=
    eq_sub_iff_add_eq.mpr hc
  have hdval : (x - y).val = d * m := by
    rw [← hdcast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hd hm)]
  have hddiv : (x - y).val / m = d := by
    rw [hdval]
    exact Nat.mul_div_cancel d hm
  refine ⟨⟨d, hdval.trans (Nat.mul_comm d m)⟩, ?_⟩
  have hk' : (k : ZMod N) = 0 := by
    by_cases h : b ≤ a
    · simp only [k, if_pos h, Nat.cast_zero]
    · simpa only [k, if_neg h] using ZMod.natCast_self N
  rw [hddiv]
  change (d : ZMod N) = (a : ZMod N) - (b : ZMod N)
  apply eq_sub_iff_add_eq.mpr
  calc
    (d : ZMod N) + (b : ZMod N) = ((d + b : ℕ) : ZMod N) := by
      rw [Nat.cast_add]
    _ = (a : ZMod N) := by rw [hdb, Nat.cast_add, hk', add_zero]

end Pull_pull_card_le

theorem pull_card_le {N : ℕ} [NeZero N] (m : ℕ) [NeZero m] (J : Finset (ZMod N)) {W : ℕ}
    (hW : ∀ T : Finset (ZMod N), IsDifferenceClique (idem J) T → T.card ≤ W)
    (T : Finset (ZMod (N * m))) (hT : IsDifferenceClique (idem (pull m J)) T) : T.card ≤ W * m := by
  classical
  let F (b : ℕ) := T.filter fun x => x.val % m = b
  let q (x : ZMod (N * m)) : ZMod N := (x.val / m : ℕ)
  have hF (b : ℕ) : (F b).card ≤ W := by
    have hmem {x : ZMod (N * m)} (hx : x ∈ F b) :
        x ∈ T ∧ x.val % m = b := Finset.mem_filter.mp hx
    have hinj : Set.InjOn q (↑(F b) : Set (ZMod (N * m))) := by
      intro x hx y hy hxy
      change x ∈ F b at hx
      change y ∈ F b at hy
      exact Pull_pull_card_le.quotient_inj m ((hmem hx).2.trans (hmem hy).2.symm) hxy
    have hclique : IsDifferenceClique (idem J) ((F b).image q) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have hxy : x ≠ y := fun h => huv (congrArg q h)
      obtain ⟨hdvd, hdiff⟩ :=
        Pull_pull_card_le.quotient_sub m ((hmem hx).2.trans (hmem hy).2.symm)
      have hz := hT x (hmem hx).1 y (hmem hy).1 hxy
      rw [idem_pull, if_pos hdvd, hdiff] at hz
      exact hz
    calc
      (F b).card = ((F b).image q).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ W := hW _ hclique
  calc
    T.card = ∑ b ∈ Finset.range m, (F b).card := by
      dsimp only [F]
      apply Finset.card_eq_sum_card_fiberwise
      intro x _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m)))
    _ ≤ ∑ _b ∈ Finset.range m, W := Finset.sum_le_sum (fun b _ => hF b)
    _ = W * m := by simp [Nat.mul_comm]

namespace Pull_exists_pull_clique

private def digit {N : ℕ} (m b : ℕ) (s : ZMod N) : ZMod (N * m) :=
  ((b + m * s.val : ℕ) : ZMod (N * m))

private theorem digit_val {N : ℕ} [NeZero N] (m b : ℕ) (s : ZMod N)
    (hb : b < m) : (digit m b s).val = b + m * s.val := by
  have hlt : b + m * s.val < N * m := calc
    b + m * s.val < m + m * s.val := Nat.add_lt_add_right hb _
    _ = m * (s.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ m * N := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (ZMod.val_lt s))
    _ = N * m := Nat.mul_comm m N
  unfold digit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem reduce_digit {N : ℕ} (m b : ℕ) (s : ZMod N) :
    (ZMod.castHom (dvd_mul_left m N) (ZMod m)) (digit m b s) = (b : ZMod m) := by
  unfold digit
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    zero_mul, add_zero]

private theorem small_cast_inj {m b c : ℕ} (hb : b < m) (hc : c < m)
    (h : (b : ZMod m) = (c : ZMod m)) : b = c := by
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
    using congrArg (fun x : ZMod m => x.val) h

private theorem digit_sub_same {N : ℕ} [NeZero N] (m b : ℕ) (s t : ZMod N) :
    digit m b s - digit m b t = ((m * (s - t).val : ℕ) : ZMod (N * m)) := by
  let a : ℕ := t.val + (s - t).val
  have ha : (a : ZMod N) = s := by
    dsimp only [a]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel
  have ham : a % N = s.val := by
    rw [← ZMod.val_natCast N a, ha]
  have heq : s.val + N * (a / N) = a := by
    rw [← ham]
    exact Nat.mod_add_div a N
  have hz : ((((N * m) * (a / N) : ℕ) : ZMod (N * m))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hcast : ((m * a : ℕ) : ZMod (N * m)) = ((m * s.val : ℕ) : ZMod (N * m)) := calc
    _ = ((m * (s.val + N * (a / N)) : ℕ) : ZMod (N * m)) :=
      congrArg (fun k : ℕ => ((m * k : ℕ) : ZMod (N * m))) heq.symm
    _ = _ := by
      rw [Nat.mul_add, ← Nat.mul_assoc m N, Nat.mul_comm m N, Nat.cast_add, hz, add_zero]
  have hadd : ((m * a : ℕ) : ZMod (N * m)) =
      ((m * t.val : ℕ) : ZMod (N * m)) + ((m * (s - t).val : ℕ) : ZMod (N * m)) := by
    dsimp only [a]
    rw [Nat.mul_add, Nat.cast_add]
  have hs := hadd.symm.trans hcast
  simp only [digit, Nat.cast_add]
  rw [← hs]
  abel

end Pull_exists_pull_clique

open Pull_exists_pull_clique in
theorem exists_pull_clique {N : ℕ} [NeZero N] (m : ℕ) [NeZero m] (J : Finset (ZMod N))
    (S : Finset (ZMod N)) (hS : IsDifferenceClique (idem J) S) :
    ∃ S' : Finset (ZMod (N * m)), IsDifferenceClique (idem (pull m J)) S' ∧ S'.card = S.card * m := by
  classical
  let f : ℕ × ZMod N → ZMod (N * m) := fun p => digit m p.1 p.2
  have hInj : Set.InjOn f (↑(Finset.range m ×ˢ S) : Set (ℕ × ZMod N)) := by
    intro p hp q hq h
    rcases p with ⟨b, s⟩
    rcases q with ⟨c, t⟩
    change (b, s) ∈ Finset.range m ×ˢ S at hp
    change (c, t) ∈ Finset.range m ×ˢ S at hq
    have hb := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hc := Finset.mem_range.mp (Finset.mem_product.mp hq).1
    change digit m b s = digit m c t at h
    have hbc : b = c := by
      apply small_cast_inj hb hc
      simpa only [reduce_digit] using congrArg (ZMod.castHom (dvd_mul_left m N) (ZMod m)) h
    subst c
    have hv : b + m * s.val = b + m * t.val := by
      simpa only [digit_val m b s hb, digit_val m b t hb] using
        congrArg (fun x : ZMod (N * m) => x.val) h
    have hst : s = t :=
      ZMod.val_injective N (mul_left_cancel₀ (NeZero.ne m) (Nat.add_left_cancel hv))
    subst t
    rfl
  refine ⟨(Finset.range m ×ˢ S).image f, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨⟨b, s⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨c, t⟩, hq, rfl⟩ := Finset.mem_image.mp hy
    change digit m b s ≠ digit m c t at hxy
    change idem (pull m J) (digit m b s - digit m c t) = 0
    obtain ⟨hb', hs⟩ := Finset.mem_product.mp hp
    obtain ⟨hc', ht⟩ := Finset.mem_product.mp hq
    have hb := Finset.mem_range.mp hb'
    have hc := Finset.mem_range.mp hc'
    by_cases hbc : b = c
    · subst c
      have hst : s ≠ t := fun h => hxy (congrArg (digit m b) h)
      have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hlt : m * (s - t).val < N * m := calc
        m * (s - t).val < m * N := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm
        _ = N * m := Nat.mul_comm m N
      have hv : (digit m b s - digit m b t).val = m * (s - t).val := by
        rw [digit_sub_same, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hd : m ∣ m * (s - t).val := dvd_mul_right m _
      have hdiv : (m * (s - t).val) / m = (s - t).val := by
        first
        | exact Nat.mul_div_cancel_left _ hm
        | rw [Nat.mul_comm m, Nat.mul_div_cancel _ hm]
      rw [idem_pull, hv, if_pos hd, hdiv, ZMod.natCast_zmod_val]
      exact hS s hs t ht hst
    · let d := digit m b s - digit m c t
      have hnd : ¬ m ∣ d.val := by
        rintro ⟨k, hk⟩
        have hzero : (ZMod.castHom (dvd_mul_left m N) (ZMod m)) d = 0 := calc
          _ = (d.val : ZMod m) := by
            rw [← map_natCast (ZMod.castHom (dvd_mul_left m N) (ZMod m)) d.val,
              ZMod.natCast_zmod_val]
          _ = 0 := by
            rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        dsimp only [d] at hzero
        simp only [map_sub, reduce_digit] at hzero
        exact hbc (small_cast_inj hb hc (sub_eq_zero.mp hzero))
      change idem (pull m J) d = 0
      rw [idem_pull, if_neg hnd]
  · rw [Finset.card_image_of_injOn hInj, Finset.card_product, Finset.card_range, Nat.mul_comm m S.card]

end SA1
