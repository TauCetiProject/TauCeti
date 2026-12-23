/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Pure
import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.NumberTheory.WeilNumber.Twist
import TauCeti.RepresentationTheory.Intertwining.MonodromyGrading
import TauCeti.RepresentationTheory.WeilDeligne.FiniteInertia

/-!
# The monodromy operator of a pure Weil–Deligne parameter is unique

Let `(V, r, N)` be a raw Weil–Deligne parameter of a group `W` over a field `E` of characteristic
zero, with finite inertia image, and let `Φ` be a geometric Frobenius lift. This file proves that if
`(V, r, N)` is pure, then its isomorphism class is determined by the representation `r`: two pure
parameters with isomorphic Weil actions are isomorphic, and they have the same weight if the space
is nonzero. In particular, for two monodromy operators `N` and `N'` which complete the same `r` to a
pure parameter, there is an automorphism of `V` commuting with `r` which conjugates `N` to `N'`.

The proof reads purity off the weight decomposition of `r(Φ)`. The parts of `V` of a given weight do
not depend on the lift `Φ`, so they are stable under `W`, and `N` lowers the weight by two. The
parameter is pure of weight `w` exactly when `N ^ j` maps the part of weight `w + j` isomorphically
onto the part of weight `w - j` for all `j ≥ 0`. This grading is defined by `r` alone, and it
determines `N` up to conjugation by `Representation.exists_equiv_apply_eq_of_isMonodromyGrading`.
The representation `r` is not assumed to be semisimple.

## Main results

* `TauCeti.WeilDeligneParameter.weightPart_r_eq_of_deg_eq`: elements of the same degree have the
  same weight parts.
* `TauCeti.WeilDeligneParameter.isPure_iff_isMonodromyGrading`: a parameter is pure of weight `w`
  exactly when the weight parts of one geometric Frobenius lift are a monodromy grading of `N`
  centred at `w`.
* `TauCeti.WeilDeligneParameter.IsPure.weightPart_eq_bot`: the weights of a pure parameter form
  unbroken strings with step two.
* `TauCeti.WeilDeligneParameter.IsPure.eq_of_equiv`: the weight of a pure parameter on a nonzero
  space is determined by its Weil action.
* `TauCeti.WeilDeligneParameter.IsPure.nonempty_iso_iff`: two pure parameters are isomorphic exactly
  when their Weil actions are.
* `TauCeti.WeilDeligneParameter.IsPure.exists_equiv_apply_N`: two monodromy operators completing the
  same Weil action to a pure parameter are conjugate by an automorphism of the Weil action.

## References

* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4 (4), for semisimple `r`.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1,
  Lemma 3.5, for parameters with values in an `L`-group.
-/

public section

namespace TauCeti.WeilDeligneParameter

open Module

variable {E W V V' : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [AddCommGroup V'] [Module E V']
  [FiniteDimensional E V'] {deg : W →* Multiplicative ℤ} {q : ℕ} {w w' : ℤ}
  {D : WeilDeligneParameter E W V deg q} {D' : WeilDeligneParameter E W V' deg q} {Φ : W}

/-! ### The weight parts of the Weil action -/

variable (D) in
/-- The monodromy operator carries the weight-`k` part of `r(x)` into the part of weight
`k + 2 deg x`. For a geometric Frobenius lift it lowers the weight by two. -/
theorem map_N_weightPart_r_le (x : W) (k : ℤ) :
    (weightPart (q : ℝ) k (D.r x)).map D.N ≤
      weightPart (q : ℝ) (2 * (deg x).toAdd + k) (D.r x) := by
  by_cases hq : 1 < q
  · have hb := isWeilNumber_ratCast_zpow (K := E) (q := (q : ℚ)) (by exact_mod_cast hq)
      (deg x).toAdd
    simp only [Rat.cast_natCast] at hb
    rw [← weightPart_smul hb]
    refine map_weightPart_le D.N ?_
    rw [← Module.End.mul_eq_comp, D.r_mul_N, LinearMap.comp_smul, Module.End.mul_eq_comp]
  · -- For `q ≤ 1` there are no Weil `q`-numbers, so the weight parts vanish.
    rw [weightPart_eq_bot_iff.2 fun α _ hα ↦ hq (by exact_mod_cast hα.one_lt), Submodule.map_bot]
    exact bot_le

/-- **The weight decomposition depends only on the degree.** If the inertia image is finite, two
elements of the same degree have the same weight parts, because they have a common nonzero power. -/
theorem weightPart_r_eq_of_deg_eq (hI : (D.r '' (deg.ker : Set W)).Finite) {x y : W}
    (hxy : deg x = deg y) (k : ℤ) :
    weightPart (q : ℝ) k (D.r x) = weightPart (q : ℝ) k (D.r y) := by
  obtain ⟨n, hn, hpow⟩ := D.exists_pow_r_eq_pow_r_of_deg_eq hI hxy
  rw [← weightPart_pow hn q.cast_nonneg, hpow, weightPart_pow hn q.cast_nonneg]

/-- If the inertia image is finite, the weight parts of every element are stable under the Weil
action. -/
theorem weightPart_r_le_comap (hI : (D.r '' (deg.ker : Set W)).Finite) (x y : W) (k : ℤ) :
    weightPart (q : ℝ) k (D.r x) ≤ (weightPart (q : ℝ) k (D.r x)).comap (D.r y) := by
  -- `r(y)` carries the weight parts of `r(x)` to those of `r(y x y⁻¹)`, of the same degree.
  rw [← Submodule.map_le_iff_le_comap]
  refine (map_weightPart_le (G := D.r (y * x * y⁻¹)) (D.r y) ?_).trans_eq
    (weightPart_r_eq_of_deg_eq hI (by simp [mul_comm]) k)
  simp [← Module.End.mul_eq_comp, ← map_mul]

/-! ### Purity in terms of the weight parts -/

/-- For a pure parameter of weight `w`, the weight parts of a geometric Frobenius lift are a
monodromy grading of `N` centred at `w`. -/
theorem IsPure.isMonodromyGrading (h : D.IsPure w) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    D.N.IsMonodromyGrading w fun k ↦ weightPart (q : ℝ) k (D.r Φ) :=
  (isGradedPure_monodromyFiltration_iff_isMonodromyGrading D.isNilpotent_N fun k ↦
    (D.map_N_weightPart_r_le Φ k).trans_eq (by rw [hΦ, toAdd_ofAdd]; ring_nf)).1 (h.isGradedPure hΦ)

/-- **Purity in terms of weights.** A parameter with finite inertia image is pure of weight `w`
exactly when, for one geometric Frobenius lift `Φ`, the parts of `V` on which `r(Φ)` has weight `k`
span `V` and `N ^ j` maps the part of weight `w + j` isomorphically onto the part of weight `w - j`
for every `j ≥ 0`. -/
theorem isPure_iff_isMonodromyGrading (hI : (D.r '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    D.IsPure w ↔ D.N.IsMonodromyGrading w fun k ↦ weightPart (q : ℝ) k (D.r Φ) := by
  refine ⟨fun h ↦ h.isMonodromyGrading hΦ, fun h ↦ isPure_iff.2 fun Φ' hΦ' ↦ ?_⟩
  simp only [weightPart_r_eq_of_deg_eq hI (hΦ.trans hΦ'.symm)] at h
  exact (isGradedPure_monodromyFiltration_iff_isMonodromyGrading D.isNilpotent_N h.map_le).2 h

/-- **The weights of a pure parameter form unbroken strings.** If a pure parameter of weight `w` has
no part of weight `w + r - 2 a`, for some `a ≤ r`, then it has no part of weight `w + r`. For
instance, a geometric Frobenius lift acting by `diag(1, q²)` has weights `0` and `4` but not `2`, so
no monodromy operator makes this action pure. -/
theorem IsPure.weightPart_eq_bot (h : D.IsPure w) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    {r a : ℕ} (ha : a ≤ r) (hbot : weightPart (q : ℝ) (w + r - 2 * a) (D.r Φ) = ⊥) :
    weightPart (q : ℝ) (w + r) (D.r Φ) = ⊥ :=
  (h.isMonodromyGrading hΦ).eq_bot_of_le ha hbot

/-- A nonzero pure parameter with a geometric Frobenius lift can only exist for `q > 1`. -/
theorem IsPure.one_lt [Nontrivial V] (h : D.IsPure w) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    1 < q := by
  by_contra hq
  refine top_ne_bot (α := Submodule E V) ?_
  rw [← (h.isMonodromyGrading hΦ).isInternal.submodule_iSup_eq_top, iSup_eq_bot]
  exact fun k ↦ weightPart_eq_bot_iff.2 fun α _ hα ↦ hq (by exact_mod_cast hα.one_lt)

/-! ### Uniqueness of the monodromy operator -/

omit [Algebra ℚ E] [FiniteDimensional E V] [FiniteDimensional E V'] in
/-- Transporting a parameter back along an isomorphism of Weil actions gives the original Weil
action. -/
private theorem transport_toLinearEquiv_symm_r (e : D.r.Equiv D'.r) :
    (D'.transport e.toLinearEquiv.symm).r = D.r := by
  ext x v
  rw [transport_r_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq]
  exact (LinearMap.congr_fun (e.isIntertwining' x) v).symm

/-- **The weight of a pure parameter is determined by its Weil action.** Two pure parameters on
nonzero spaces with isomorphic Weil actions have the same weight. -/
theorem IsPure.eq_of_equiv [Nontrivial V] (h : D.IsPure w) (h' : D'.IsPure w')
    (e : D.r.Equiv D'.r) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) : w = w' := by
  -- Transport the second parameter to the space of the first.
  have h₁ := ((D'.transportIso e.toLinearEquiv.symm).isPure_iff.1 h').isMonodromyGrading hΦ
  rw [transport_toLinearEquiv_symm_r] at h₁
  exact (h.isMonodromyGrading hΦ).eq_of_isMonodromyGrading h₁

/-- **The monodromy operator of a pure parameter is unique.** Let `D` and `D'` be pure parameters
on the same space with the same Weil action, whose inertia image is finite. Then an automorphism of
the Weil action conjugates the monodromy operator of `D` to that of `D'`. The Weil action need not
be semisimple, and the weights are not assumed to agree. -/
theorem IsPure.exists_equiv_apply_N {D' : WeilDeligneParameter E W V deg q} (h : D.IsPure w)
    (h' : D'.IsPure w') (hr : D'.r = D.r) (hI : (D.r '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    ∃ e : D.r.Equiv D.r, ∀ v, e (D.N v) = D'.N (e v) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨.refl _, fun _ ↦ Subsingleton.elim _ _⟩
  have hq : (q : E) ≠ 0 := by
    have := algebraRat.charZero E
    exact_mod_cast (zero_lt_one.trans (h.one_lt hΦ)).ne'
  obtain rfl : w = w' := h.eq_of_equiv h' (hr ▸ .refl _) hΦ
  have hG := h'.isMonodromyGrading hΦ
  rw [hr] at hG
  -- Both operators are rescaled by the character `x ↦ q ^ deg x`.
  refine Representation.exists_equiv_apply_eq_of_isMonodromyGrading
    (χ := (zpowersHom Eˣ (Units.mk0 (q : E) hq)).comp deg)
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun k y ↦ weightPart_r_le_comap hI Φ y k)
    (h.isMonodromyGrading hΦ) hG
  · simpa [zpowersHom_apply, Module.End.mul_eq_comp] using D.r_mul_N x
  · simpa [zpowersHom_apply, Module.End.mul_eq_comp, hr] using D'.r_mul_N x

/-- **A pure Weil–Deligne parameter is determined by its Weil action.** Two pure parameters, with
finite inertia image, are isomorphic exactly when their Weil actions are isomorphic
representations. The Weil actions need not be semisimple, and the weights are not assumed to
agree. -/
theorem IsPure.nonempty_iso_iff (h : D.IsPure w) (h' : D'.IsPure w')
    (hI : (D.r '' (deg.ker : Set W)).Finite) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    Nonempty (Iso D D') ↔ Nonempty (D.r.Equiv D'.r) := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f.toRepresentationEquiv⟩, fun ⟨e⟩ ↦ ?_⟩
  -- Transport `D'` to the space of `D` and compose the resulting automorphism with `e`.
  obtain ⟨a, ha⟩ := h.exists_equiv_apply_N ((D'.transportIso e.toLinearEquiv.symm).isPure_iff.1 h')
    (transport_toLinearEquiv_symm_r e) hI hΦ
  refine ⟨⟨a.trans e, LinearMap.ext fun v ↦ ?_⟩⟩
  have hv := congrArg e (ha v)
  rw [transport_N_apply, LinearEquiv.symm_symm] at hv
  exact hv.trans (e.apply_symm_apply _)

end TauCeti.WeilDeligneParameter
