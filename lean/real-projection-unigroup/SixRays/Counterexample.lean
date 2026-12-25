import SixRays.Statement

/-! A nonzero signed sum of six rays of `ℝ³` in the kernel of the natural map. -/

namespace HJS.SixRays

theorem k_eq : k = pair 2 (√11) (2 * √3) + Unigroup.of (ray !₂[4, -√11, 0])
    - pair 2 (-√11) (2 * √3) - Unigroup.of (ray !₂[4, √11, 0]) := by
  unfold k pair; abel

/-- A valuation ring of `ℂ` above `3` containing `√(-11)`. -/
theorem exists_val3 : ∃ O : ValuationSubring ℂ, Complex.I * (√11 : ℂ) ∈ O ∧ (3 : ℂ)⁻¹ ∉ O ∧
    (2 - Complex.I * (√11 : ℂ))⁻¹ ∈ O ∧ (4 + Complex.I * (√11 : ℂ))⁻¹ ∈ O := by
  set θ : ℂ := Complex.I * (√11 : ℂ) with hθ
  have hs : ((√11 : ℝ) : ℂ) ^ 2 = 11 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  have hθ2 : θ * θ = ((-11 : ℤ) : ℂ) := by
    rw [hθ]; push_cast
    linear_combination ((√11 : ℝ) : ℂ) ^ 2 * Complex.I_sq - hs
  let f : ℤ√(-11) →+* ℂ := Zsqrtd.lift ⟨θ, hθ2⟩
  let A : Subring ℂ := f.range
  have hf : ∀ r : ℤ√(-11), f r = (r.re : ℂ) + (r.im : ℂ) * θ := fun r => rfl
  have hθA : θ ∈ A := ⟨⟨0, 1⟩, by simp [hf]⟩
  let z : A := ⟨2 + θ, A.add_mem (ofNat_mem A 2) hθA⟩
  have hne : Ideal.span {(3 : A), z} ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 h)
    obtain ⟨_, r, rfl⟩ := a
    obtain ⟨_, t, rfl⟩ := b
    have h' : f r * 3 + f t * (2 + θ) = 1 := congrArg Subtype.val hab
    have e : (((3 * r.re + 2 * t.re - 11 * t.im : ℤ) : ℝ) : ℂ)
        + (((3 * r.im + 2 * t.im + t.re : ℤ) : ℝ) : ℂ) * θ = 1 := by
      rw [← h', hf, hf]; push_cast
      linear_combination -(t.im : ℂ) * hθ2.trans (by norm_num : ((-11 : ℤ) : ℂ) = -11)
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [hθ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add] at e1 e2
    have h11 : (√11 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have e3 := (mul_eq_zero.1 e2).resolve_right h11
    norm_cast at e1 e3
    omega
  obtain ⟨V, hV, hn⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
  have hθV : θ ∈ V := hV hθA
  have m3 : ((3 : ℕ) : V) ∈ IsLocalRing.maximalIdeal V := by
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact hn ⟨3, Ideal.subset_span (Set.mem_insert _ _), rfl⟩
  have mz : (⟨2 + θ, hV z.2⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact hn ⟨z, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
  -- an element of `V` outside the maximal ideal has its inverse in `V`
  have inv : ∀ w : V, w ∉ IsLocalRing.maximalIdeal V → (w : ℂ)⁻¹ ∈ V := fun w hw => by
    have hu : IsUnit w := by
      by_contra h
      exact hw ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.1 hu
    have h1 : (w : ℂ) * (u : ℂ) = 1 := congrArg Subtype.val hu'
    rw [inv_eq_of_mul_eq_one_right h1]
    exact u.2
  have h1m : (1 : V) ∉ IsLocalRing.maximalIdeal V := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).2 h)
  refine ⟨V, hθV, ?_, ?_, ?_⟩
  · intro h
    apply h1m
    have e : (1 : V) = ((3 : ℕ) : V) * ⟨(3 : ℂ)⁻¹, h⟩ := by
      ext; push_cast; exact (mul_inv_cancel₀ (three_ne_zero' ℂ)).symm
    rw [e]
    exact Ideal.mul_mem_right _ _ m3
  · have hw : 2 - θ ∈ V := sub_mem (natCast_mem V 2) hθV
    refine inv ⟨_, hw⟩ fun h => h1m ?_
    have e : (1 : V) = ⟨_, hw⟩ + ⟨2 + θ, hV z.2⟩ - ((3 : ℕ) : V) := by
      ext; show (1 : ℂ) = (2 - θ) + (2 + θ) - 3; ring
    rw [e]
    exact sub_mem (add_mem h mz) m3
  · have hw : 4 + θ ∈ V := add_mem (natCast_mem V 4) hθV
    refine inv ⟨_, hw⟩ fun h => h1m ?_
    have e : (1 : V) = ⟨2 + θ, hV z.2⟩ + ((3 : ℕ) : V) - ⟨_, hw⟩ := by
      ext; show (1 : ℂ) = (2 + θ) + 3 - (4 + θ); ring
    rw [e]
    exact sub_mem (add_mem mz m3) h

/-- The six-term element is nonzero. -/
theorem k_ne_zero : k ≠ 0 := by
  obtain ⟨O, hθ, h3, hm, hp⟩ := exists_val3
  have hs : ((√11 : ℝ) : ℂ) ^ 2 = 11 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  have ht : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have s11 : (√11 : ℝ) ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have s3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have I2 := Complex.I_sq
  have ne : ∀ a b : ℝ, a ≠ 0 → (a : ℂ) + Complex.I * b ≠ 0 := fun a b ha e => ha <| by
    simpa using congrArg Complex.re e
  have ne2 : (2 : ℂ) + Complex.I * (√11 : ℂ) ≠ 0 := by simpa using ne 2 (√11) two_ne_zero
  have ne2' : (2 : ℂ) - Complex.I * (√11 : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using ne 2 (-√11) two_ne_zero
  have ne4 : (4 : ℂ) + Complex.I * (√11 : ℂ) ≠ 0 := by simpa using ne 4 (√11) four_ne_zero
  have ne4' : (4 : ℂ) - Complex.I * (√11 : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using ne 4 (-√11) four_ne_zero
  have hn : ∀ n : ℕ, (n : ℂ) ∈ O := fun n => natCast_mem O n
  have htO : (2 * (√3 : ℂ)) ∈ O := mem_of_sq_mem O <| by
    have e : (2 * (√3 : ℂ)) ^ 2 = (12 : ℕ) := by push_cast; linear_combination 4 * ht
    rw [e]; exact hn 12
  have bad : (2 * (√3 : ℂ)) / (2 + Complex.I * (√11 : ℂ)) ∉ O := fun h => h3 <| by
    have e : (3 : ℂ)⁻¹ = (2 * (√3 : ℂ) / (2 + Complex.I * (√11 : ℂ))) ^ 2 *
        (((5 : ℕ) : ℂ) * (2 - Complex.I * (√11 : ℂ))⁻¹) ^ 2 - ((1 : ℕ) : ℂ) := by
      have h15 : (2 + Complex.I * (√11 : ℂ)) * (2 - Complex.I * (√11 : ℂ)) = 15 := by
        linear_combination (-((√11 : ℝ) : ℂ) ^ 2) * I2 + hs
      have e5 : ((5 : ℕ) : ℂ) * (2 - Complex.I * (√11 : ℂ))⁻¹
          = (2 + Complex.I * (√11 : ℂ)) / 3 := by
        rw [← div_eq_mul_inv, div_eq_div_iff ne2' three_ne_zero, h15]; norm_num
      rw [e5, ← mul_pow, div_mul_div_cancel₀ ne2, div_pow, mul_pow, ht]; norm_num
    rw [e]
    exact sub_mem (mul_mem (pow_mem h 2) (pow_mem (mul_mem (hn 5) hm) 2)) (hn 1)
  have p1 : muHom O (pair 2 (√11) (2 * √3)) = 0 :=
    mu_pair_bad O 2 (√11) (2 * √3) 27 (by rw [mul_pow, s11, s3]; norm_num) (by norm_num)
      (by simpa using bad)
  have p2 : muHom O (pair 2 (-√11) (2 * √3))
      = QuotientAddGroup.mk (2 * (2 - Complex.I * (√11 : ℂ)) ^ 2 / 27) := by
    have := mu_pair_good O 2 (-√11) (2 * √3) 27 (by rw [neg_sq, mul_pow, s11, s3]; norm_num)
      (by norm_num) (ne 2 _ two_ne_zero) (by
        have := mul_mem htO hm
        simpa [div_eq_mul_inv, sub_eq_add_neg] using this)
    simpa [sub_eq_add_neg] using this
  have planar : ∀ y : ℝ, y ^ 2 = 11 → muHom O (.of (ray !₂[4, y, 0]))
      = QuotientAddGroup.mk ((4 + Complex.I * y) ^ 2 / 27) := fun y hy => by
    rw [mu_ray O _ 27 (by norm_num) (by simp [hy]; norm_num)]
    have hc : (4 : ℂ) + Complex.I * y ≠ 0 := by simpa using ne 4 y four_ne_zero
    simp [g, ca, cc, hc]
  have p3 : muHom O (.of (ray !₂[4, -√11, 0])) = 0 := by
    rw [planar _ (by rw [neg_sq, s11]), QuotientAddGroup.eq_zero_iff]
    have e : (4 + Complex.I * ((-√11 : ℝ) : ℂ)) ^ 2 / 27
        = ((27 : ℕ) : ℂ) * ((4 + Complex.I * (√11 : ℂ))⁻¹) ^ 2 := by
      have h27 : (4 - Complex.I * (√11 : ℂ)) * (4 + Complex.I * (√11 : ℂ)) = 27 := by
        linear_combination (-((√11 : ℝ) : ℂ) ^ 2) * I2 + hs
      rw [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, eq_div_of_mul_eq ne4 h27]
      push_cast; field_simp
    rw [e]
    show ((27 : ℕ) : ℂ) * ((4 + Complex.I * (√11 : ℂ))⁻¹) ^ 2 ∈ O
    exact mul_mem (hn 27) (pow_mem hp 2)
  have p4 := planar (√11) s11
  intro h
  have h0 := congrArg (muHom O) h
  rw [k_eq, map_sub, map_sub, map_add, map_zero, p1, p2, p3, p4, add_zero, zero_sub,
    ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at h0
  apply h3
  have h0' : _ ∈ O := h0
  convert h0' using 1
  linear_combination ((√11 : ℝ) : ℂ) ^ 2 / 9 * I2 - hs / 9

/-- The projection onto a ray in the horizontal plane. -/
theorem naturalMap_planar (x y n : ℝ) (hn : x ^ 2 + y ^ 2 = n) (w : E3) :
    naturalMap E3 (.of (ray !₂[x, y, 0])) w =
      !₂[(x * w 0 + y * w 1) * x / n, (x * w 0 + y * w 1) * y / n, 0] := by
  have h1 : ‖(!₂[x, y, 0] : E3)‖ ^ 2 = n := by
    rw [← real_inner_self_eq_norm_sq, inner_E3, ← hn]; simp; ring
  rw [naturalMap_of]
  simp only [ray]
  rw [Submodule.starProjection_singleton, h1, inner_E3]
  ext i
  fin_cases i <;> simp <;> ring

/-- The six-term element lies in the kernel of the natural map. -/
theorem naturalMap_k : naturalMap E3 k = 0 := by
  have s11 : (√11 : ℝ) ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have s3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext w i
  simp only [k_eq, map_add, map_sub, add_apply, sub_apply]
  rw [naturalMap_pair 2 (√11) (2 * √3) 27 (by rw [mul_pow, s11, s3]; norm_num),
    naturalMap_pair 2 (-√11) (2 * √3) 27 (by rw [neg_sq, mul_pow, s11, s3]; norm_num),
    naturalMap_planar 4 (-√11) 27 (by rw [neg_sq, s11]; norm_num),
    naturalMap_planar 4 (√11) 27 (by rw [s11]; norm_num)]
  fin_cases i <;> simp <;> ring

end HJS.SixRays
