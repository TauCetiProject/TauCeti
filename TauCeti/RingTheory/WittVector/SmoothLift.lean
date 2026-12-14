/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Lifting formally smooth algebras to Witt vectors

Let `p` be a prime, `W` a commutative ring, `T` a formally smooth `W`-algebra, and `B` a perfect
ring of characteristic `p`. Whenever `T →ₐ[W] B` is surjective with kernel `(p)` and `W` acts on
`W(B)` compatibly with `WittVector.constantCoeff`, formal smoothness lifts `T →ₐ[W] B` across the
`(p)`-adically complete surjection `W(B) → B` to a `W`-algebra homomorphism `k : T →ₐ[W] W(B)`.
Because `W(B)` is `p`-torsion-free with `ker constantCoeff = (p)`, any such lift `k` induces a
bijection on `p`-adic completions (`AdicCompletion.map (Ideal.span {(p : W)}) k.toLinearMap`).

In particular, for a perfect ring `A` of characteristic `p`, an additive commutative monoid `G`,
and a formally smooth `W(A)[G]`-algebra `T` whose reduction `B = A[G] ⊗_{W(A)[G]} T` is perfect of
characteristic `p`, equipping `W(B)` with the `W(A)[G]`-algebra structure sending monoid elements to
Teichmüller lifts produces a `W(A)`-algebra homomorphism `k : T →ₐ[W(A)] W(B)` lifting `t ↦ 1 ⊗ₜ t`
that is bijective on `p`-adic completions. This is the Witt-vector lifting step used in the
crystalline comparison for étale algebras over monoid algebras (e.g. `O_C[G]`).

## Main results

* `AlgHom.bijective_adicCompletion_map_of_constantCoeff_comp`: an `R`-algebra map
  `k : T →ₐ[R] W(B)` into the Witt vectors of a perfect ring `B` of characteristic `p` is bijective
  on `p`-adic completions whenever `constantCoeff ∘ k` is surjective with kernel `(p)`.
* `TauCeti.WittVector.exists_algHom_bijective_adicCompletion_of_formallySmooth`: lifts a surjective
  `W`-algebra map `q : T →ₐ[W] B` with kernel `(p)` from a formally smooth `W`-algebra `T` to
  `k : T →ₐ[W] W(B)` bijective on `p`-adic completions.
* `TauCeti.WittVector.ker_mapRingHom_constantCoeff`: for a perfect ring `A` of characteristic `p`,
  the kernel of `AddMonoidAlgebra.mapRingHom G WittVector.constantCoeff : W(A)[G] →+* A[G]` is
  `(p)`.
* `RingHom.addMonoidAlgebraToWittVector`,
  `RingHom.addMonoidAlgebraToWittVector_single`,
  `RingHom.addMonoidAlgebraToWittVector_single_zero`,
  `RingHom.addMonoidAlgebraToWittVector_single_one`,
  `RingHom.addMonoidAlgebraToWittVector_coeff_zero`: the canonical ring homomorphism
  `W(A)[G] →+* W(B)` attached to `A[G] →+* B` via Teichmüller lifts, its `@[simp]` evaluation
  lemmas on `AddMonoidAlgebra.single`, and its zeroth Witt coordinate (`WittVector.constantCoeff`).
* `TauCeti.WittVector.exists_algHom_addMonoidAlgebra_bijective_adicCompletion`: lifts a formally
  smooth `W(A)[G]`-algebra `T` with perfect reduction `B = A[G] ⊗_{W(A)[G]} T` to a
  `W(A)`-algebra map `k : T →ₐ[W(A)] W(B)` lifting `t ↦ 1 ⊗ₜ t` and bijective on `p`-adic
  completions.

## References

* Adapted from `grh-lean`, `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean`
  (`New.Variety.isCompletionBijective_witt_tensor`,
  `New.Variety.exists_isCompletionBijective_witt_tensor`) at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal TensorProduct WittVector

namespace AlgHom

open scoped Pointwise in
/-- If `k : T →ₐ[R] W(B)` into the Witt vectors of a perfect ring `B` of characteristic `p` has
`constantCoeff ∘ k` surjective with kernel `(p)`, then `k` induces a bijection on `p`-adic
completions. -/
theorem bijective_adicCompletion_map_of_constantCoeff_comp {p : ℕ} [Fact p.Prime]
    {R T B : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [CommRing B] [CharP B p] [PerfectRing B p] [Algebra R (WittVector p B)]
    (k : T →ₐ[R] WittVector p B)
    (h_surj : Function.Surjective (WittVector.constantCoeff.comp k.toRingHom))
    (h_ker : RingHom.ker (WittVector.constantCoeff.comp k.toRingHom) = Ideal.span {(p : T)}) :
    Function.Bijective (AdicCompletion.map (Ideal.span {(p : R)}) k.toLinearMap) := by
  have h_ker_witt : RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B) =
      Ideal.span {(p : WittVector p B)} :=
    WittVector.ker_constantCoeff
  rw [AdicCompletion.map_bijective_iff]
  refine ⟨fun y ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨t, ht⟩ := h_surj (y.coeff 0)
    refine ⟨t, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hmem : k t - y ∈ Ideal.span {(p : WittVector p B)} := by
      rw [← h_ker_witt, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact ht
    simpa [Ideal.smul_top_eq_map, Ideal.map_span] using hmem
  · have hreg : IsSMulRegular (WittVector p B) (p : R) := by
      intro x y hxy
      dsimp only at hxy
      have hmul : (x - y) * (p : WittVector p B) = 0 := by
        rw [sub_mul, mul_comm x, mul_comm y, ← map_natCast (algebraMap R (WittVector p B)),
          ← Algebra.smul_def, ← Algebra.smul_def, hxy, sub_self]
      exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul)
    have h1 : (((p : R) • ⊤ : Submodule R (WittVector p B)).comap k.toLinearMap) ≤ (p : R) • ⊤ := by
      intro t ht
      have hkt : k t ∈ Ideal.span {(p : WittVector p B)} := by
        simpa [Submodule.mem_comap, ← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map,
          Ideal.map_span] using ht
      have ht' : t ∈ Ideal.span {(p : T)} := by
        rw [← h_ker, RingHom.mem_ker, RingHom.comp_apply]
        exact RingHom.mem_ker.mp (h_ker_witt ▸ hkt)
      simpa [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Ideal.map_span] using ht'
    simpa only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] using
      hreg.comap_pow_smul_top_le h1 n

end AlgHom

namespace TauCeti.WittVector

/-- A surjective `W`-algebra map `q : T →ₐ[W] B` with kernel `(p)` from a formally smooth
`W`-algebra `T` to a perfect ring `B` of characteristic `p` lifts to a `W`-algebra map
`k : T →ₐ[W] W(B)` that is bijective on `p`-adic completions. -/
theorem exists_algHom_bijective_adicCompletion_of_formallySmooth {p : ℕ} [Fact p.Prime]
    {W T B : Type*} [CommRing W] [CommRing T] [Algebra W T] [Algebra.FormallySmooth W T]
    [CommRing B] [CharP B p] [PerfectRing B p]
    [Algebra W (WittVector p B)] [Algebra W B]
    (h_comm : ∀ w : W, WittVector.constantCoeff (algebraMap W (WittVector p B) w) =
      algebraMap W B w)
    (q : T →ₐ[W] B) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q.toRingHom = Ideal.span {(p : T)}) :
    ∃ k : T →ₐ[W] WittVector p B,
      (∀ t : T, WittVector.constantCoeff (k t) = q t) ∧
      Function.Bijective (AdicCompletion.map (Ideal.span {(p : W)}) k.toLinearMap) := by
  let coeff₀ : WittVector p B →ₐ[W] B :=
    { toRingHom := WittVector.constantCoeff, commutes' := h_comm }
  have h_ker : RingHom.ker (coeff₀ : WittVector p B →+* B) = Ideal.span {(p : WittVector p B)} :=
    WittVector.ker_constantCoeff
  have : IsAdicComplete (RingHom.ker (coeff₀ : WittVector p B →+* B)) (WittVector p B) := by
    rw [h_ker]
    infer_instance
  let e : (WittVector p B ⧸ RingHom.ker (coeff₀ : WittVector p B →+* B)) ≃ₐ[W] B :=
    Ideal.quotientKerAlgEquivOfSurjective (f := coeff₀) (WittVector.constantCoeff_surjective p)
  obtain ⟨k, hk⟩ :=
    Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (e.symm.toAlgHom.comp q)
  have hk_coeff : ∀ t : T, WittVector.constantCoeff (k t) = q t := fun t ↦
    e.eq_symm_apply.mp (AlgHom.congr_fun hk t)
  have h_comp : WittVector.constantCoeff.comp k.toRingHom = q.toRingHom :=
    RingHom.ext hk_coeff
  exact ⟨k, hk_coeff, k.bijective_adicCompletion_map_of_constantCoeff_comp
    (h_comp ▸ hq_surj) (h_comp ▸ hq_ker)⟩

/-- For a perfect ring `A` of characteristic `p`, the kernel of the coefficientwise reduction
`W(A)[G] →+* A[G]` along `WittVector.constantCoeff` is `(p)`. -/
theorem ker_mapRingHom_constantCoeff {p : ℕ} [Fact p.Prime]
    {A G : Type*} [CommRing A] [CharP A p] [PerfectRing A p] [AddMonoid G] :
    RingHom.ker (AddMonoidAlgebra.mapRingHom G (WittVector.constantCoeff (p := p) (R := A))) =
      Ideal.span {(p : AddMonoidAlgebra (WittVector p A) G)} := by
  rw [AddMonoidAlgebra.ker_mapRingHom, WittVector.ker_constantCoeff, Ideal.map_span,
    Set.image_singleton, map_natCast]

end TauCeti.WittVector

namespace RingHom

/-- The canonical ring homomorphism `W(A)[G] →+* W(B)` attached to a ring homomorphism
`f : A[G] →+* B`, sending `a` to `W(f ∘ single 0) a` and `g ∈ G` to the Teichmüller lift
`[f (single g 1)]`. -/
noncomputable def addMonoidAlgebraToWittVector {p : ℕ} [Fact p.Prime] {A G B : Type*}
    [CommRing A] [AddMonoid G] [CommRing B] (f : AddMonoidAlgebra A G →+* B) :
    AddMonoidAlgebra (WittVector p A) G →+* WittVector p B :=
  AddMonoidAlgebra.liftNCRingHom
    (WittVector.map (f.comp AddMonoidAlgebra.singleZeroRingHom))
    ((WittVector.teichmuller p).comp (f.toMonoidHom.comp (AddMonoidAlgebra.of A G)))
    fun _ _ ↦ Commute.all _ _

/-- Evaluation of `addMonoidAlgebraToWittVector f` on a monomial `single g a`. -/
@[simp]
theorem addMonoidAlgebraToWittVector_single {p : ℕ} [Fact p.Prime] {A G B : Type*}
    [CommRing A] [AddMonoid G] [CommRing B] (f : AddMonoidAlgebra A G →+* B)
    (g : G) (a : WittVector p A) :
    f.addMonoidAlgebraToWittVector (AddMonoidAlgebra.single g a) =
      WittVector.map (f.comp AddMonoidAlgebra.singleZeroRingHom) a *
        WittVector.teichmuller p (f (AddMonoidAlgebra.single g 1)) := by
  simp [addMonoidAlgebraToWittVector, AddMonoidAlgebra.liftNCRingHom_single,
    AddMonoidAlgebra.of_apply]

/-- Evaluation of `addMonoidAlgebraToWittVector f` on a constant term `single 0 a`. -/
@[simp high]
theorem addMonoidAlgebraToWittVector_single_zero {p : ℕ} [Fact p.Prime] {A G B : Type*}
    [CommRing A] [AddMonoid G] [CommRing B] (f : AddMonoidAlgebra A G →+* B)
    (a : WittVector p A) :
    f.addMonoidAlgebraToWittVector (AddMonoidAlgebra.single (0 : G) a) =
      WittVector.map (f.comp AddMonoidAlgebra.singleZeroRingHom) a := by
  rw [addMonoidAlgebraToWittVector_single, ← AddMonoidAlgebra.one_def, map_one, map_one, mul_one]

/-- Evaluation of `addMonoidAlgebraToWittVector f` on a monoid element `single g 1`. -/
@[simp high]
theorem addMonoidAlgebraToWittVector_single_one {p : ℕ} [Fact p.Prime] {A G B : Type*}
    [CommRing A] [AddMonoid G] [CommRing B] (f : AddMonoidAlgebra A G →+* B) (g : G) :
    f.addMonoidAlgebraToWittVector (AddMonoidAlgebra.single g 1) =
      WittVector.teichmuller p (f (AddMonoidAlgebra.single g 1)) := by
  rw [addMonoidAlgebraToWittVector_single, map_one, one_mul]

/-- The zeroth Witt coordinate of `addMonoidAlgebraToWittVector f w` agrees with reducing
coefficients via `WittVector.constantCoeff` and then applying `f`. -/
@[simp]
theorem addMonoidAlgebraToWittVector_coeff_zero {p : ℕ} [Fact p.Prime] {A G B : Type*}
    [CommRing A] [AddMonoid G] [CommRing B] (f : AddMonoidAlgebra A G →+* B)
    (w : AddMonoidAlgebra (WittVector p A) G) :
    (f.addMonoidAlgebraToWittVector w).coeff 0 =
      f (AddMonoidAlgebra.mapRingHom G WittVector.constantCoeff w) := by
  have h_eq : WittVector.constantCoeff.comp f.addMonoidAlgebraToWittVector =
      f.comp (AddMonoidAlgebra.mapRingHom G (WittVector.constantCoeff (p := p))) := by
    apply AddMonoidAlgebra.ringHom_ext'
    · ext a
      simp [AddMonoidAlgebra.singleZeroRingHom_apply]
    · ext g
      simp [AddMonoidAlgebra.of_apply]
  exact RingHom.congr_fun h_eq w

end RingHom

namespace TauCeti.WittVector

/-- Let `A` be a perfect ring of characteristic `p`, `G` an additive commutative monoid, and `T` a
formally smooth `W(A)[G]`-algebra whose reduction `B = A[G] ⊗_{W(A)[G]} T` is perfect of
characteristic `p`. Then there exists a `W(A)`-algebra homomorphism `k : T →ₐ[W(A)] W(B)` lifting
`t ↦ 1 ⊗ₜ t` that is bijective on `p`-adic completions. -/
theorem exists_algHom_addMonoidAlgebra_bijective_adicCompletion {p : ℕ} [Fact p.Prime]
    {A G T : Type*} [CommRing A] [CharP A p] [PerfectRing A p] [AddCommMonoid G]
    [CommRing T] [Algebra (AddMonoidAlgebra (WittVector p A) G) T]
    [Algebra (WittVector p A) T]
    [IsScalarTower (WittVector p A) (AddMonoidAlgebra (WittVector p A) G) T]
    [Algebra.FormallySmooth (AddMonoidAlgebra (WittVector p A) G) T]
    [Algebra (AddMonoidAlgebra (WittVector p A) G) (AddMonoidAlgebra A G)]
    (hAG : algebraMap (AddMonoidAlgebra (WittVector p A) G) (AddMonoidAlgebra A G) =
      AddMonoidAlgebra.mapRingHom G WittVector.constantCoeff)
    [CharP (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T) p]
    [PerfectRing (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T) p]
    [Algebra (WittVector p A)
      (WittVector p (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T))]
    (hw : ∀ a : WittVector p A,
      algebraMap (WittVector p A)
        (WittVector p (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T)) a =
      WittVector.map
        (Algebra.TensorProduct.includeLeftRingHom.comp AddMonoidAlgebra.singleZeroRingHom) a) :
    ∃ k : T →ₐ[WittVector p A]
        WittVector p (AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T),
      (∀ t : T, WittVector.constantCoeff (k t) = (1 ⊗ₜ t :
        AddMonoidAlgebra A G ⊗[AddMonoidAlgebra (WittVector p A) G] T)) ∧
      Function.Bijective
        (AdicCompletion.map (Ideal.span {(p : WittVector p A)}) k.toLinearMap) := by
  let W := AddMonoidAlgebra (WittVector p A) G
  let B := AddMonoidAlgebra A G ⊗[W] T
  let _ : Algebra W (WittVector p B) :=
    (Algebra.TensorProduct.includeLeftRingHom
      (R := W) (A := AddMonoidAlgebra A G) (B := T)).addMonoidAlgebraToWittVector.toAlgebra
  have h_comm : ∀ w : W, WittVector.constantCoeff (algebraMap W (WittVector p B) w) =
      algebraMap W B w := fun w ↦ by
    simp [W, B, RingHom.algebraMap_toAlgebra, ← hAG, Algebra.TensorProduct.algebraMap_apply]
  have h_surj_AG : Function.Surjective (algebraMap W (AddMonoidAlgebra A G)) := by
    rw [hAG, AddMonoidAlgebra.coe_mapRingHom]
    exact AddMonoidAlgebra.map_surjective _ (WittVector.constantCoeff_surjective p)
  have h_ker_AG : RingHom.ker (algebraMap W (AddMonoidAlgebra A G)) = Ideal.span {(p : W)} := by
    rw [hAG]
    exact ker_mapRingHom_constantCoeff (p := p) (A := A) (G := G)
  have hq_surj : Function.Surjective
      (Algebra.TensorProduct.includeRight (R := W) (A := AddMonoidAlgebra A G) (B := T)) :=
    Algebra.TensorProduct.includeRight_surjective T h_surj_AG
  have hq_ker : RingHom.ker
      (Algebra.TensorProduct.includeRight (R := W) (A := AddMonoidAlgebra A G) (B := T)).toRingHom =
      Ideal.span {(p : T)} := by
    rw [Algebra.TensorProduct.ker_includeRight_of_surjective h_surj_AG, h_ker_AG, Ideal.map_span,
      Set.image_singleton, map_natCast]
  obtain ⟨k, hk_coeff, _⟩ := exists_algHom_bijective_adicCompletion_of_formallySmooth
    h_comm (Algebra.TensorProduct.includeRight (R := W) (A := AddMonoidAlgebra A G) (B := T))
    hq_surj hq_ker
  let k' : T →ₐ[WittVector p A] WittVector p B :=
    { toRingHom := k.toRingHom
      commutes' a := by
        simp [IsScalarTower.algebraMap_apply (WittVector p A) W T, W, B, hw,
          AddMonoidAlgebra.coe_algebraMap, RingHom.algebraMap_toAlgebra] }
  have h_comp : WittVector.constantCoeff.comp k'.toRingHom =
      (Algebra.TensorProduct.includeRight (R := W) (A := AddMonoidAlgebra A G)
        (B := T)).toRingHom :=
    RingHom.ext hk_coeff
  exact ⟨k', hk_coeff, k'.bijective_adicCompletion_map_of_constantCoeff_comp
    (h_comp ▸ hq_surj) (h_comp ▸ hq_ker)⟩

end TauCeti.WittVector
