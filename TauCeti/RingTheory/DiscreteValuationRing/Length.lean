/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Determinant

/-!
# Quotient lengths and squarefreeness in discrete valuation rings

The length of `R/I` for a nonzero ideal of a discrete valuation ring is the exponent of its
maximal ideal in `I`, and `I` is the maximal ideal raised to that length. This is the local length
calculation used for different ideals and for relative ideal norms.

The quotient by `(x)` has length `v(x)`
(`IsDiscreteValuationRing.length_quotient_span_singleton_eq_addVal`), and an ideal containing `x`
has colength at most `v(x)` (`IsDiscreteValuationRing.length_quotient_le_addVal`). Likewise, for
`m` with trivial annihilator, the line `O (a m)` has colength `v(a)` in the line `O m`
(`TauCeti.IsDiscreteValuationRing.length_quotient_span_singleton_smul`).

An element is squarefree exactly when the length of the quotient by its principal
ideal (`Ring.ord`) is at most one. This detects reducedness of principal divisors at
codimension-one points.

A module of finite length over a discrete valuation ring is torsion, a module is torsion exactly
when each of its elements is killed by a power of a uniformizer
(`IsDiscreteValuationRing.isTorsion_iff_isTorsion'_powers`), and if a torsion module is not
annihilated by `a`, its `a`-torsion submodule has length at least `v(a)`
(`IsDiscreteValuationRing.addVal_le_length_torsionBy`). A submodule of finite colength in
`O^ι` is spanned by the rows of a square matrix. The rows of a square matrix `M` span
a submodule of colength `v(det M)`, infinite when `det M = 0`
(`Matrix.length_quotient_span_range_eq_addVal_det`). For an arbitrary rectangular matrix with a
nonempty family of full-column row selections, the row-span colength is the least valuation of
such a minor (`Matrix.isLeast_length_quotient_span_range_row`).

## References

* N. Bourbaki, *Algebra*, Chapter VII, §4 (Elementary divisors).
* S. Lang, *Algebra*, Chapter III, §7 (Modules over principal ideal domains).
* The rectangular row-span colength theorem is adapted from `grh-lean`,
  `src/Lib/General/Algebra/SharpMinors.lean`
  (Copyright 2026 Anthropic, PBC, Apache 2.0), and
  `IsDiscreteValuationRing.addVal_le_length_torsionBy` is adapted from
  `New.Selmer.addVal_le_length_torsionBy` in `src/Lib/General/Algebra/BlockFittingBound.lean` of
  https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Ideal

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The length of the quotient by a nonzero ideal of a discrete valuation ring is its
multiplicity at the maximal ideal. -/
theorem length_quotient_eq_multiplicity (I : Ideal R) (hI : I ≠ ⊥) :
    Module.length R (R ⧸ I) = multiplicity (maximalIdeal R) I := by
  have hgen : Submodule.IsPrincipal.generator I ≠ 0 := by
    intro hzero
    apply hI
    rw [← span_singleton_generator I, hzero, span_singleton_zero]
  rw [← span_singleton_generator I, ← Ring.ord]
  exact (Ring.ord_eq_addVal _).trans
    (TauCeti.IsDiscreteValuationRing.addVal_eq_multiplicity_span_singleton hgen)

/-- The quotient of a discrete valuation ring by a nonzero ideal has finite length. -/
theorem length_quotient_ne_top (I : Ideal R) (hI : I ≠ ⊥) : Module.length R (R ⧸ I) ≠ ⊤ := by
  rw [length_quotient_eq_multiplicity I hI]
  exact ENat.natCast_ne_top _

/-- The finite colength of a nonzero ideal in a discrete valuation ring is at least the colength
of any larger ideal. -/
theorem toNat_length_quotient_le_of_le {I J : Ideal R} (hI : I ≠ ⊥) (h : I ≤ J) :
    (Module.length R (R ⧸ J)).toNat ≤ (Module.length R (R ⧸ I)).toNat :=
  ENat.toNat_le_toNat (TauCeti.length_quotient_anti h) (I.length_quotient_ne_top hI)

/-- A nonzero ideal `I` of a discrete valuation ring is the power of the maximal ideal whose
exponent is the length of `R ⧸ I`. -/
theorem eq_maximalIdeal_pow_length_quotient (I : Ideal R) (hI : I ≠ ⊥) :
    I = maximalIdeal R ^ (Module.length R (R ⧸ I)).toNat := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  rw [← span_singleton_pow, ← hϖ.maximalIdeal_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

end Ideal

namespace TauCeti.Ring

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- In a discrete valuation ring an element is squarefree exactly when the quotient by
its principal ideal has length at most one. -/
theorem squarefree_iff_ord_le_one {f : R} :
    Squarefree f ↔ Ring.ord R f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [Ring.ord_eq_addVal]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf hπ
  rw [Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_def' u hπ n]
  constructor
  · intro h
    obtain h | h := h.of_mul_right.eq_zero_or_one_of_pow_of_not_isUnit hπ.not_isUnit <;>
      simp [h]
  · intro hn
    have hn : n ≤ 1 := by exact_mod_cast hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · simpa using (associated_unit_mul_left π u u.isUnit).squarefree_iff.mpr hπ.squarefree

end TauCeti.Ring

namespace IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- A module containing an element with trivial annihilator, here the image of an injective map
`O → M`, has infinite length over a discrete valuation ring. -/
theorem length_eq_top_of_injective {M : Type*} [AddCommGroup M] [Module O M] {f : O →ₗ[O] M}
    (hf : Function.Injective f) : Module.length O M = ⊤ :=
  top_le_iff.1 (TauCeti.length_self_eq_top_of_ringKrullDim_pos
    (by rw [ringKrullDim_eq_one O]; exact zero_lt_one) ▸ Module.length_le_of_injective f hf)

/-- A module of finite length over a discrete valuation ring is torsion. -/
theorem isTorsion_of_length_ne_top {M : Type*} [AddCommGroup M] [Module O M]
    (hM : Module.length O M ≠ ⊤) : Module.IsTorsion O M := by
  intro x
  by_contra hx
  refine hM (length_eq_top_of_injective (f := LinearMap.toSpanSingleton O M x) fun r s h ↦ ?_)
  rw [← sub_eq_zero]
  by_contra hrs
  exact hx ⟨⟨r - s, mem_nonZeroDivisors_of_ne_zero hrs⟩, by simpa [sub_smul, sub_eq_zero] using h⟩

/-- **Torsion modules over a discrete valuation ring are primary.** For a uniformizer `ϖ`, an
`O`-module is torsion exactly when each of its elements is killed by a power of `ϖ`. -/
theorem isTorsion_iff_isTorsion'_powers {M : Type*} [AddCommMonoid M] [Module O M] {ϖ : O}
    (hϖ : Irreducible ϖ) : Module.IsTorsion O M ↔ Module.IsTorsion' M (Submonoid.powers ϖ) := by
  rw [Submodule.isTorsion'_powers_iff]
  refine ⟨fun hM x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨r, hr⟩ := @hM x
    obtain ⟨m, u, hu⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero r.property) hϖ
    refine ⟨m, ?_⟩
    have h : (u : O) • ϖ ^ m • x = 0 := by
      rw [smul_smul, ← hu]
      exact hr
    simpa [smul_smul] using congr_arg ((↑u⁻¹ : O) • ·) h
  · obtain ⟨m, hm⟩ := h x
    exact ⟨⟨ϖ ^ m, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hϖ.ne_zero)⟩, hm⟩

/-- If `M` is a torsion module over a discrete valuation ring `O` and `a` does not annihilate all
of `M`, then the `a`-torsion submodule of `M` contains a copy of `O ⧸ Ideal.span {a}`, so its
length is at least `addVal O a`. -/
theorem addVal_le_length_torsionBy {M : Type*} [AddCommGroup M] [Module O M]
    (hM : Module.IsTorsion O M) {a : O} (h_ne : Submodule.torsionBy O M a ≠ ⊤) :
    addVal O a ≤ Module.length O (Submodule.torsionBy O M a) := by
  obtain ⟨z, hz⟩ : ∃ z : M, a • z ≠ 0 := by
    by_contra h
    push Not at h
    exact h_ne (eq_top_iff.2 fun z _ ↦ h z)
  obtain ⟨b, hb⟩ : ∃ b : O, ∀ t : O, t • z = 0 ↔ b ∣ t :=
    (IsPrincipalIdealRing.principal (LinearMap.ker (LinearMap.toSpanSingleton O M z))).principal.imp
      fun b h_ann t ↦ by
        rw [← LinearMap.toSpanSingleton_apply O M z t, ← LinearMap.mem_ker, h_ann,
          Ideal.mem_span_singleton]
  obtain ⟨c, rfl⟩ : a ∣ b := (ValuationRing.dvd_total a b).resolve_right fun h ↦ hz ((hb a).2 h)
  have hc : c ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := @hM z
    exact nonZeroDivisors.ne_zero r.property (zero_dvd_iff.1 (by simpa using (hb r).1 hr))
  let w : Submodule.torsionBy O M a := ⟨c • z, by simp [smul_smul, hb]⟩
  let mulW : O →ₗ[O] Submodule.torsionBy O M a := LinearMap.toSpanSingleton O _ w
  have h_ker : Ideal.span {a} = LinearMap.ker mulW := by
    ext t
    have h_smul : t • w = 0 ↔ a * c ∣ t * c := by simp [w, Subtype.ext_iff, smul_smul, hb]
    simp [mulW, h_smul, Ideal.mem_span_singleton, mul_dvd_mul_iff_right hc]
  rw [← Ring.ord_eq_addVal, Ring.ord]
  exact Module.length_le_of_injective ((Ideal.span {a}).liftQ mulW h_ker.le)
    (LinearMap.ker_eq_bot.1 ((Ideal.span {a}).ker_liftQ_eq_bot' mulW h_ker))

/-- If `M` is a torsion module over a discrete valuation ring `O` whose `a`-torsion has length
strictly less than `addVal O a`, then `a` annihilates all of `M`. -/
theorem torsionBy_eq_top_of_length_lt_addVal {M : Type*} [AddCommGroup M] [Module O M]
    (hM : Module.IsTorsion O M) {a : O}
    (hlt : Module.length O (Submodule.torsionBy O M a) < addVal O a) :
    Submodule.torsionBy O M a = ⊤ :=
  by_contra fun h_ne ↦ hlt.not_ge (addVal_le_length_torsionBy hM h_ne)

/-- If `M` is a torsion module over a discrete valuation ring `O` whose `a`-torsion has length
strictly less than `addVal O a`, then `M` has the same length as its `a`-torsion. -/
theorem length_eq_length_torsionBy_of_lt_addVal {M : Type*} [AddCommGroup M] [Module O M]
    (hM : Module.IsTorsion O M) {a : O}
    (hlt : Module.length O (Submodule.torsionBy O M a) < addVal O a) :
    Module.length O M = Module.length O (Submodule.torsionBy O M a) := by
  rw [torsionBy_eq_top_of_length_lt_addVal hM hlt, Module.length_top]

/-- A submodule of finite colength in `O^ι` is spanned by the rows of a square matrix: it is free
(`O` is a principal ideal domain) and contains `c • O^ι` for some `c ≠ 0`, so it has rank
`card ι`. -/
theorem exists_matrix_span_range_row_eq {ι : Type*} [Finite ι] (R : Submodule O (ι → O))
    (hR : Module.length O ((ι → O) ⧸ R) ≠ ⊤) :
    ∃ M : Matrix ι ι O, Submodule.span O (Set.range M.row) = R := by
  have := Fintype.ofFinite ι
  obtain ⟨c, hc_ann, hc⟩ :=
    Submodule.annihilator_top_inter_nonZeroDivisors (isTorsion_of_length_ne_top hR)
  have hcR : ∀ v : ι → O, c • v ∈ R := fun v ↦ by
    have := Submodule.mem_annihilator.1 hc_ann (R.mkQ v) Submodule.mem_top
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hfin : Module.finrank O R = Fintype.card ι := by
    refine le_antisymm ((Submodule.finrank_le R).trans_eq (Module.finrank_fintype_fun_eq_card O)) ?_
    let g : (ι → O) →ₗ[O] R := (LinearMap.lsmul O _ c).codRestrict R hcR
    have hg : Function.Injective g := fun v w h ↦
      smul_right_injective _ hc0 (congrArg Subtype.val h)
    simpa using LinearMap.finrank_le_finrank_of_injective hg
  obtain ⟨k, b₀⟩ := Submodule.basisOfPid (Pi.basisFun O ι) R
  have hk : Fintype.card (Fin k) = Fintype.card ι := by
    rw [← hfin, Module.finrank_eq_card_basis b₀]
  let b : Module.Basis ι O R := b₀.reindex (Fintype.equivOfCardEq hk)
  refine ⟨Matrix.of fun i ↦ (b i : ι → O), ?_⟩
  have hrow : (Matrix.of fun i ↦ (b i : ι → O)).row = R.subtype ∘ b := by
    ext i j
    simp [Matrix.row_apply]
  -- The rows are the basis vectors `b i`, which span `R`.
  rw [hrow, Set.range_comp, Submodule.span_image, b.span_eq]
  simp

/-- The quotient by the principal ideal `(x)` has length the valuation of `x`, infinite for
`x = 0`. This is `Ring.ord_eq_addVal` with `Ring.ord` unfolded. -/
theorem length_quotient_span_singleton_eq_addVal (x : O) :
    Module.length O (O ⧸ Ideal.span {x}) = addVal O x :=
  Ring.ord_eq_addVal x

/-- The quotient by `(x ^ n)` has `n` times the length of the quotient by `(x)`; over a discrete
valuation ring no hypothesis on `x` is needed. -/
theorem length_quotient_span_pow_eq (x : O) (n : ℕ) :
    Module.length O (O ⧸ Ideal.span {x ^ n}) = n * Module.length O (O ⧸ Ideal.span {x}) := by
  rw [length_quotient_span_singleton_eq_addVal, length_quotient_span_singleton_eq_addVal,
    AddValuation.map_pow, nsmul_eq_mul]

/-- An ideal containing `x` has colength at most the valuation of `x`. -/
theorem length_quotient_le_addVal {J : Ideal O} {x : O} (hx : x ∈ J) :
    Module.length O (O ⧸ J) ≤ addVal O x :=
  (TauCeti.length_quotient_anti ((Ideal.span_singleton_le_iff_mem J).2 hx)).trans_eq
    (Ring.ord_eq_addVal x)

/-- If an ideal `J` contains `ϖ ^ m * u` with `ϖ` a uniformizer and `u` a unit, then `O ⧸ J` has
length at most `m`. -/
theorem length_quotient_le_of_pow_mul_mem {ϖ : O} (hϖ : Irreducible ϖ) {J : Ideal O} {m : ℕ}
    {u : O} (hu : IsUnit u) (hJ : ϖ ^ m * u ∈ J) :
    Module.length O (O ⧸ J) ≤ m := by
  refine (length_quotient_le_addVal hJ).trans_eq ?_
  simp [addVal_uniformizer hϖ, (addVal_eq_zero_iff).2 hu]

end IsDiscreteValuationRing

namespace TauCeti.IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [_root_.IsDiscreteValuationRing O]

open _root_.IsDiscreteValuationRing in
/-- **Index of a rescaled line.** If `x` has trivial annihilator, the quotient of the line `O x`
by the line `O (a x)` has length the valuation of `a`, infinite for `a = 0`: the map `r ↦ r x`
identifies it with `O ⧸ (a)`. -/
theorem length_quotient_span_singleton_smul {M : Type*} [AddCommGroup M] [Module O M] {x : M}
    (hx : Function.Injective (LinearMap.toSpanSingleton O M x)) (a : O) :
    Module.length O (↥(O ∙ x) ⧸ (O ∙ (a • x)).comap (O ∙ x).subtype) = addVal O a := by
  have h₁ : (⊤ : Submodule O O).map (LinearMap.toSpanSingleton O M x) = O ∙ x := by
    rw [Submodule.map_top, LinearMap.range_toSpanSingleton]
  have h₂ : Submodule.map (LinearMap.toSpanSingleton O M x) (Ideal.span {a}) = O ∙ (a • x) := by
    rw [← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton,
      LinearMap.toSpanSingleton_apply]
  rw [← h₁, ← h₂, TauCeti.length_quotient_comap_subtype_map hx,
    TauCeti.length_quotient_comap_subtype_top, length_quotient_span_singleton_eq_addVal]

end TauCeti.IsDiscreteValuationRing

namespace Matrix

open IsDiscreteValuationRing LinearMap

variable {ι O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Fintype ι]
  [DecidableEq ι]

/-- The rows of a singular square matrix over a discrete valuation ring span a submodule of
infinite colength: a nonzero vector `y` with `M y = 0` gives a functional vanishing on the rows,
and a coordinate on which `y` does not vanish embeds `O` in the quotient. -/
theorem length_quotient_span_range_eq_top {M : Matrix ι ι O} (hM : M.det = 0) :
    Module.length O ((ι → O) ⧸ Submodule.span O (Set.range M.row)) = ⊤ := by
  obtain ⟨y, hy, hMy⟩ := M.exists_mulVec_eq_zero_iff.2 hM
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  set S := Submodule.span O (Set.range M.row)
  have hS : ∀ v ∈ S, v ⬝ᵥ y = 0 := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      exact congrFun hMy j
    | zero => simp
    | add v w _ _ hv hw => rw [add_dotProduct, hv, hw, add_zero]
    | smul c v _ hv => rw [smul_dotProduct, hv, smul_zero]
  refine length_eq_top_of_injective (f := toSpanSingleton O _ (S.mkQ (Pi.single i 1)))
    fun r s h ↦ ?_
  -- `h` says `r • eᵢ ≡ s • eᵢ` modulo `S`, so `(r - s) • eᵢ ∈ S` is orthogonal to `y`.
  have hrs : (r - s) • Pi.single i (1 : O) ∈ S := by
    rw [sub_smul]
    refine (Submodule.Quotient.eq S).1 ?_
    simpa only [Submodule.Quotient.mk_smul, toSpanSingleton_apply, Submodule.mkQ_apply] using h
  simpa [sub_eq_zero, show y i ≠ 0 from hi] using hS _ hrs

/-- **Cokernel length and determinant for rows.** The rows of a square matrix `M` over a discrete
valuation ring span a submodule of `O^ι` of colength `v(det M)`, both sides infinite when
`det M = 0`. -/
theorem length_quotient_span_range_eq_addVal_det (M : Matrix ι ι O) :
    Module.length O ((ι → O) ⧸ Submodule.span O (Set.range M.row)) = addVal O M.det := by
  rcases eq_or_ne M.det 0 with hM | hM
  · rw [length_quotient_span_range_eq_top hM, hM, AddValuation.map_zero]
  have hrange : Submodule.span O (Set.range M.row) = LinearMap.range Mᵀ.mulVecLin := by
    rw [range_mulVecLin, col_transpose]
  rw [hrange, length_quotient_range_mulVecLin_eq_ord_det _ (by rwa [det_transpose]),
    det_transpose, Ring.ord_eq_addVal]

section Rectangular

open Module Submodule

variable {κ k : Type*} [Fintype k] [DecidableEq k]

/-- Over a discrete valuation ring `O`, for any matrix `M : Matrix κ k O` with `Nonempty (k → κ)`,
the quotient `(k → O) ⧸ span O (Set.range M.row)` has length equal to the least additive valuation
of a maximal minor `(M.submatrix f _root_.id).det`. -/
theorem isLeast_length_quotient_span_range_row [Nonempty (k → κ)] (M : Matrix κ k O) :
    IsLeast (addVal O '' Set.range fun f : k → κ ↦ (M.submatrix f _root_.id).det)
      (length O ((k → O) ⧸ span O (Set.range M.row))) := by
  let v (f : k → κ) : ℕ∞ := addVal O (M.submatrix f _root_.id).det
  have h_lower (f : k → κ) : length O ((k → O) ⧸ span O (Set.range M.row)) ≤ v f := by
    have h_le : span O (Set.range (M.submatrix f _root_.id).row) ≤ span O (Set.range M.row) :=
      span_mono (Set.range_comp_subset_range f M.row)
    simpa only [length_quotient_span_range_eq_addVal_det] using
      length_le_of_surjective _ (factor_surjective h_le)
  refine ⟨?_, Set.forall_mem_image.2 (Set.forall_mem_range.2 h_lower)⟩
  rcases eq_or_ne (length O ((k → O) ⧸ span O (Set.range M.row))) ⊤ with h_top | h_fin
  · let f₁ : k → κ := Classical.arbitrary (k → κ)
    exact ⟨(M.submatrix f₁ _root_.id).det, ⟨f₁, rfl⟩,
      (top_le_iff.1 (h_top ▸ h_lower f₁)).trans h_top.symm⟩
  · obtain ⟨N, hN⟩ := IsDiscreteValuationRing.exists_matrix_span_range_row_eq _ h_fin
    let f₀ : k → κ := Function.argmin v
    have h_dvd : (M.submatrix f₀ _root_.id).det ∣ N.det :=
      dvd_det_of_forall_row_mem_span
        (fun f ↦ addVal_le_iff_dvd.1 (Function.argmin_le v f))
        fun i ↦ hN.le (subset_span ⟨i, rfl⟩)
    have h_upper : v f₀ ≤ length O ((k → O) ⧸ span O (Set.range M.row)) :=
      (addVal_le_iff_dvd.2 h_dvd).trans_eq (by rw [← hN, length_quotient_span_range_eq_addVal_det])
    exact ⟨(M.submatrix f₀ _root_.id).det, ⟨f₀, rfl⟩, h_upper.antisymm (h_lower f₀)⟩

end Rectangular

end Matrix
