/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit.Subquotient
public import TauCeti.GroupTheory.SurfaceGroup.Basic
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.GroupTheory.FreeGroup.Abelianization
import TauCeti.GroupTheory.SurfaceGroup.Abelianization
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Semisimple.NonSemisimple
import TauCeti.RepresentationTheory.Socle

/-!
# Unipotent representations factoring through abelianization

Given an additive homomorphism `a : G →* Multiplicative H` from a monoid `G` into an `R`-module
`H`, the representation `Representation.abelianizationUnipotent R a` of `G` on `H × R` acts by

`γ • (v, t) = (v + t • (a γ).toAdd, t)`.

Every operator `ρ γ - 1` has square zero, so the representation is unipotent. Whenever `a ≠ 1` over
a field `k`, the invariant hyperplane `H × 0` has no invariant complement: `ρ` is non-semisimple
with socle `H × 0` and ascending socle filtration reaching `⊤` at step `2`.

Any group automorphism `φ : MulAut G` that acts on `H` through a linear automorphism
`e : H ≃ₗ[R] H` satisfies `ρ.comp φ ≅ ρ`, so the conjugacy class of `ρ` is fixed under `φ`.
Thus every abelianization unipotent representation for which all automorphisms in a subgroup
`K ≤ MulAut G` preserve the `R`-module structure on `H` has a **singleton** (hence finite)
conjugacy orbit under `K`. We instantiate this for:

* free groups `FreeGroup (Fin N)`
  (`freeGroupUnipotent N R : FreeGroup (Fin N) →* GL (Fin (N + 1)) R`) under all of `Aut(F_N)`;
* closed orientable surface groups `S⁺(g, 0)`
  (`orientableUnipotent g R : Orientable g 0 →* GL (Fin (2 * g + 1)) R`) under
  `Orientable.pureMappingClassAut g 0` (= `Aut(S⁺(g, 0))`).

In characteristic zero with `1 ≤ N` (respectively `1 ≤ g`), these representations have infinite
image, fixed conjugacy class under every automorphism (hence finite conjugacy orbit), unipotent
operators `(ρ γ - 1) ^ 2 = 0`, and are non-semisimple extensions of trivial representations.

Finally, for `g ≥ 1` and `[Field k] [CharZero k]`, the quotient of the surface-group
abelianization representation by the invariant line `k · (e_{a₀}, 0)` fails to have finite
conjugacy orbit under `Orientable.pureMappingClassAut g 0`: the handle transvections
`TauCeti.SurfaceGroup.Orientable.handleTransvectionAut` (`a₀ ↦ b₀ ^ m * a₀`, `m ∈ ℤ`) produce
pullbacks with pairwise distinct kernels. This witnesses that quotients by non-characteristic
subrepresentations need not preserve finite conjugacy orbits.

## Main definitions

* `Representation.abelianizationUnipotent`: unipotent representation on `H × R` attached to
  `a : G →* Multiplicative H`.
* `Representation.abelianizationUnipotentSub`: the invariant hyperplane `H × 0`.
* `TauCeti.unipotentVectorMatrixHom`: block upper unitriangular embedding
  `Multiplicative (ι → R) →* GL (Option ι) R`.
* `TauCeti.freeGroupUnipotent`: rank-`N` abelianization unipotent representation
  `FreeGroup (Fin N) →* GL (Fin (N + 1)) R`.
* `TauCeti.orientableUnipotent`: genus-`g` abelianization unipotent representation
  `Orientable g 0 →* GL (Fin (2 * g + 1)) R`.

## Main results

* `Representation.abelianizationUnipotent_sub_one_mul_sub_one`,
  `Representation.isNilpotent_abelianizationUnipotent_sub_one`: unipotency of
  `abelianizationUnipotent`.
* `Representation.isSemisimpleRepresentation_abelianizationUnipotent_iff`,
  `Representation.socle_abelianizationUnipotent_of_ne_one`,
  `Representation.socleFiltration_two_abelianizationUnipotent_eq_top`: non-semisimplicity and Loewy
  structure.
* `TauCeti.conjugacyClass_comp_abelianizationUnipotent_of_equiv`,
  `TauCeti.hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_equiv`: fixed conjugacy class and
  finite conjugacy orbit whenever automorphisms lift to `H ≃ₗ[R] H`.
* `TauCeti.equivOfGLFreeGroupUnipotent`, `TauCeti.freeGroupUnipotent_of`,
  `TauCeti.isNilpotent_freeGroupUnipotent_sub_one`,
  `TauCeti.conjugacyClass_comp_freeGroupUnipotent_eq`,
  `TauCeti.hasFiniteConjugacyOrbitUnder_freeGroupUnipotent`,
  `TauCeti.infinite_range_freeGroupUnipotent`,
  `TauCeti.not_isSemisimpleRepresentation_ofGL_freeGroupUnipotent`,
  `TauCeti.socleFiltration_two_ofGL_freeGroupUnipotent_eq_top`: fixed conjugacy class, finite
  conjugacy orbit, unipotency, generator matrices, infinite image, and non-semisimplicity for free
  groups.
* `TauCeti.equivOfGLOrientableUnipotent`, `TauCeti.orientableUnipotent_a`,
  `TauCeti.orientableUnipotent_b`, `TauCeti.isNilpotent_orientableUnipotent_sub_one`,
  `TauCeti.conjugacyClass_comp_orientableUnipotent_eq`,
  `TauCeti.hasFiniteConjugacyOrbitUnder_orientableUnipotent`,
  `TauCeti.infinite_range_orientableUnipotent`,
  `TauCeti.not_isSemisimpleRepresentation_ofGL_orientableUnipotent`,
  `TauCeti.socleFiltration_two_ofGL_orientableUnipotent_eq_top`: fixed conjugacy class, finite
  conjugacy orbit, unipotency, generator matrices, infinite image, and non-semisimplicity for closed
  orientable surface groups.
* `TauCeti.hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_orientable` and
  `TauCeti.not_hasFiniteConjugacyOrbitUnder_quotient_abelianizationUnipotent`: positive half and
  counterexample showing a quotient by a non-characteristic invariant line can have infinite
  conjugacy orbit.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), §1.1 and §2.1.
-/

public section

noncomputable section

section General

namespace Representation

section Monoid

variable (R : Type*) [CommSemiring R] {G H : Type*} [Monoid G] [AddCommGroup H] [Module R H]
  (a : G →* Multiplicative H)

/-- **Abelianization unipotent representation**: given `a : G →* Multiplicative H`, `γ : G` acts on
`H × R` by `(v, t) ↦ (v + t • (a γ).toAdd, t)`. -/
def abelianizationUnipotent : Representation R G (H × R) where
  toFun γ :=
    { toFun := fun x ↦ (x.1 + x.2 • (a γ).toAdd, x.2)
      map_add' := fun x y ↦ Prod.ext (by simp [add_smul]; abel) rfl
      map_smul' := fun c x ↦ Prod.ext (by simp [smul_add, smul_smul]) rfl }
  map_one' := LinearMap.ext fun x ↦ Prod.ext (by simp) rfl
  map_mul' γ δ := LinearMap.ext fun x ↦ Prod.ext (by
    -- Expand `(a (γ * δ)).toAdd` into `(a γ).toAdd + (a δ).toAdd` across the product carrier.
    change x.1 + x.2 • (a (γ * δ)).toAdd =
      (x.1 + x.2 • (a δ).toAdd) + x.2 • (a γ).toAdd
    rw [map_mul, toAdd_mul, smul_add, add_assoc, add_comm (x.2 • (a γ).toAdd)]) rfl

variable {R}

@[simp]
theorem abelianizationUnipotent_apply (γ : G) (x : H × R) :
    abelianizationUnipotent R a γ x = (x.1 + x.2 • (a γ).toAdd, x.2) :=
  (rfl)

@[simp]
theorem abelianizationUnipotent_eq_one_iff : abelianizationUnipotent R a = 1 ↔ a = 1 := by
  constructor
  · intro h
    ext γ
    have hv := congrArg (fun ρ : Representation R G (H × R) ↦ (ρ γ (0, 1)).1) h
    simpa using hv
  · rintro rfl
    apply MonoidHom.ext
    intro γ
    apply LinearMap.ext
    rintro ⟨v, t⟩
    exact Prod.ext (by simp) (by simp)

/-- A linear equivalence `e : H' ≃ₗ[R] H` intertwining `a' : G' →* Multiplicative H'` with
`a ∘ φ` induces an equivalence
`(abelianizationUnipotent R a).comp φ ≅ abelianizationUnipotent R a'`. -/
def abelianizationUnipotent.equivOfLinearEquiv {G' H' : Type*} [Monoid G']
    [AddCommGroup H'] [Module R H'] {φ : G' →* G} {a' : G' →* Multiplicative H'}
    (e : H' ≃ₗ[R] H) (he : ∀ γ, e (a' γ).toAdd = (a (φ γ)).toAdd) :
    Representation.Equiv ((abelianizationUnipotent R a).comp φ) (abelianizationUnipotent R a') :=
  let e' : (H × R) ≃ₗ[R] (H' × R) := LinearEquiv.prodCongr e.symm (LinearEquiv.refl R R)
  Representation.Equiv.mk e' fun γ ↦
    LinearMap.ext fun ⟨v, t⟩ ↦ Prod.ext (by
      simp [e', map_add, map_smul, ← he γ]) (by simp [e'])

variable (R)

/-- **The invariant hyperplane `H × 0`** inside `abelianizationUnipotent R a`. -/
def abelianizationUnipotentSub : Subrepresentation (abelianizationUnipotent R a) where
  toSubmodule := LinearMap.ker (LinearMap.snd R H R)
  apply_mem_toSubmodule _ _ hx := hx

variable {R}

@[simp]
theorem mem_abelianizationUnipotentSub_iff (x : H × R) :
    x ∈ abelianizationUnipotentSub R a ↔ x.2 = 0 :=
  Iff.rfl

@[simp]
theorem toSubmodule_abelianizationUnipotentSub :
    (abelianizationUnipotentSub R a).toSubmodule = LinearMap.ker (LinearMap.snd R H R) :=
  (rfl)

/-- `abelianizationUnipotent R a` acts trivially on `H × 0`. -/
instance isTrivial_abelianizationUnipotentSub :
    (abelianizationUnipotentSub R a).toRepresentation.IsTrivial where
  out γ := LinearMap.ext fun ⟨⟨v, t⟩, ht⟩ ↦ Subtype.ext <| Prod.ext
    (by simp [show t = 0 from ht]) rfl

end Monoid

section Ring

variable {R : Type*} [CommRing R] {G H : Type*} [Monoid G] [AddCommGroup H] [Module R H]
  (a : G →* Multiplicative H)

theorem abelianizationUnipotent_sub_one_apply (γ : G) (x : H × R) :
    (abelianizationUnipotent R a γ - 1) x = (x.2 • (a γ).toAdd, 0) :=
  Prod.ext (by simp [sub_eq_add_neg]) (sub_self x.2)

/-- Every product of two shifted operators `(ρ γ - 1) * (ρ δ - 1)` vanishes. -/
theorem abelianizationUnipotent_sub_one_mul_sub_one (γ δ : G) :
    (abelianizationUnipotent R a γ - 1) * (abelianizationUnipotent R a δ - 1) = 0 := by
  apply LinearMap.ext
  rintro ⟨v, t⟩
  exact Prod.ext (by simp) (by simp)

/-- Every operator in `abelianizationUnipotent R a` is unipotent of exponent at most `2`. -/
theorem isNilpotent_abelianizationUnipotent_sub_one (γ : G) :
    IsNilpotent (abelianizationUnipotent R a γ - 1) :=
  ⟨2, by rw [sq, abelianizationUnipotent_sub_one_mul_sub_one]⟩

/-- `abelianizationUnipotent R a` acts trivially on the quotient `(H × R) ⧸ (H × 0)`. -/
instance isTrivial_quotient_abelianizationUnipotentSub :
    (abelianizationUnipotentSub R a).quotient.IsTrivial where
  out γ := LinearMap.ext fun x ↦ by
    obtain ⟨⟨v, t⟩, rfl⟩ := (abelianizationUnipotentSub R a).toSubmodule.mkQ_surjective x
    -- Express the quotient action on `mkQ (v, t)` via `mkQ (ρ γ (v, t))`.
    change (abelianizationUnipotentSub R a).toSubmodule.mkQ
        (abelianizationUnipotent R a γ (v, t)) =
      (abelianizationUnipotentSub R a).toSubmodule.mkQ (v, t)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact sub_self t

end Ring

section Field

variable {k G H : Type*} [Field k] [Monoid G] [AddCommGroup H] [Module k H]
  (a : G →* Multiplicative H)

/-- `abelianizationUnipotent k a` is semisimple if and only if `a = 1`. -/
theorem isSemisimpleRepresentation_abelianizationUnipotent_iff :
    (abelianizationUnipotent k a).IsSemisimpleRepresentation ↔ a = 1 := by
  refine ⟨fun hsem ↦ by_contra fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := DFunLike.ne_iff.mp ha
    have hγ' : abelianizationUnipotent k a γ (0, 1) ≠ (0, 1) := by
      simpa [abelianizationUnipotent_apply] using hγ
    exact Representation.not_isSemisimpleRepresentation_of_apply_ne
      (abelianizationUnipotentSub k a)
      (fun g w hw ↦ congrArg Subtype.val
        ((abelianizationUnipotentSub k a).toRepresentation.isTrivial_apply g ⟨w, hw⟩))
      (fun g v ↦ by simp)
      hγ' hsem
  · have : (abelianizationUnipotent k a).IsTrivial :=
      ⟨fun γ ↦ by rw [(abelianizationUnipotent_eq_one_iff a).mpr ha]; rfl⟩
    exact isSemisimpleRepresentation_of_isTrivial _

/-- When `a ≠ 1`, the socle of `abelianizationUnipotent k a` is the invariant hyperplane `H × 0`.
-/
theorem socle_abelianizationUnipotent_of_ne_one (ha : a ≠ 1) :
    (abelianizationUnipotent k a).socle = abelianizationUnipotentSub k a := by
  have hsub_sem : (abelianizationUnipotentSub k a).toRepresentation.IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_of_isTrivial _
  have hsub_le : abelianizationUnipotentSub k a ≤ (abelianizationUnipotent k a).socle :=
    le_socle_iff_isSemisimpleRepresentation.mpr hsub_sem
  refine le_antisymm ?_ hsub_le
  intro x hx
  by_contra hx2
  -- `x ∉ H × 0` means `x.2 ≠ 0`, so `k · x + (H × 0)` spans all of `H × k`.
  have hx2' : x.2 ≠ 0 := hx2
  have htop : (abelianizationUnipotent k a).socle = ⊤ := top_unique fun y _ ↦ by
    have hdiff : (y.1 - (y.2 * x.2⁻¹) • x.1, (0 : k)) ∈
        abelianizationUnipotentSub k a := rfl
    have heq : y = (y.2 * x.2⁻¹) • x + (y.1 - (y.2 * x.2⁻¹) • x.1, 0) :=
      Prod.ext (by simp) (by simp [hx2'])
    rw [heq]
    exact (abelianizationUnipotent k a).socle.toSubmodule.add_mem
      ((abelianizationUnipotent k a).socle.toSubmodule.smul_mem _ hx) (hsub_le hdiff)
  have hsem : (abelianizationUnipotent k a).IsSemisimpleRepresentation :=
    socle_eq_top_iff.mp htop
  exact ha ((isSemisimpleRepresentation_abelianizationUnipotent_iff a).mp hsem)

/-- The ascending socle filtration of `abelianizationUnipotent k a` always reaches `⊤` by step `2`.
-/
@[simp]
theorem socleFiltration_two_abelianizationUnipotent_eq_top :
    (abelianizationUnipotent k a).socleFiltration 2 = ⊤ := by
  rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
    socleFiltration_succ_toSubmodule, socleFiltration_one]
  have hsub_sem : (abelianizationUnipotentSub k a).toRepresentation.IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_of_isTrivial _
  have hsub_le : abelianizationUnipotentSub k a ≤ (abelianizationUnipotent k a).socle :=
    le_socle_iff_isSemisimpleRepresentation.mpr hsub_sem
  have : (abelianizationUnipotent k a).socle.quotient.IsTrivial := ⟨fun γ ↦
    LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := (abelianizationUnipotent k a).socle.toSubmodule.mkQ_surjective q
      -- Rewrite the quotient action via `mkQ` difference lying in the socle.
      change (abelianizationUnipotent k a).socle.toSubmodule.mkQ
          (abelianizationUnipotent k a γ x) =
        (abelianizationUnipotent k a).socle.toSubmodule.mkQ x
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hsub_le (show (abelianizationUnipotent k a γ x - x).2 = 0 by simp)⟩
  have hq : (abelianizationUnipotent k a).socle.quotient.socle = ⊤ :=
    socle_eq_top_iff.mpr (isSemisimpleRepresentation_of_isTrivial _)
  rw [hq, Subrepresentation.toSubmodule_top, Submodule.comap_top]

end Field

end Representation

end General

namespace TauCeti

section FiniteOrbitCriterion

/-- **Fixed conjugacy class criterion for abelianization unipotent representations**: if an
automorphism `φ` lifts to a linear automorphism of `H` compatible with `a`, then the `φ`-pullback
of `(abelianizationUnipotent R a).asGroupHom` lies in the same conjugacy class. -/
theorem conjugacyClass_comp_abelianizationUnipotent_of_equiv
    {R G H : Type*} [CommSemiring R] [Group G] [AddCommGroup H] [Module R H]
    (a : G →* Multiplicative H) {φ : MulAut G}
    (hφ : ∃ e : H ≃ₗ[R] H, ∀ γ, e (a γ).toAdd = (a (φ γ)).toAdd) :
    ((Representation.abelianizationUnipotent R a).asGroupHom.comp φ.toMonoidHom).conjugacyClass =
      (Representation.abelianizationUnipotent R a).asGroupHom.conjugacyClass := by
  obtain ⟨e, he⟩ := hφ
  let f := Representation.abelianizationUnipotent.equivOfLinearEquiv a
    (φ := φ.toMonoidHom) (a' := a) e he
  let u : (Module.End R (H × R))ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv f.symm.toLinearEquiv
  refine MonoidHom.conjugacyClass_eq_iff.mpr
    ⟨u, MonoidHom.ext fun g ↦ Units.ext <| LinearMap.ext fun v ↦ ?_⟩
  have hfv : f ((Representation.abelianizationUnipotent R a) (φ g) v) =
      (Representation.abelianizationUnipotent R a) g (f v) :=
    f.toIntertwiningMap.isIntertwining _ _ g v
  exact (f.symm_apply_apply _).symm.trans (congrArg f.symm hfv)

/-- **Finite conjugacy orbit criterion for abelianization unipotent representations**: if every
automorphism `φ ∈ K` lifts to a linear automorphism of `H` compatible with `a`, then
`abelianizationUnipotent R a` has finite (in fact singleton) conjugacy orbit under `K`. -/
theorem hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_equiv
    {R G H : Type*} [CommSemiring R] [Group G] [AddCommGroup H] [Module R H]
    (a : G →* Multiplicative H) (K : Subgroup (MulAut G))
    (hK : ∀ φ ∈ K, ∃ e : H ≃ₗ[R] H, ∀ γ, e (a γ).toAdd = (a (φ γ)).toAdd) :
    HasFiniteConjugacyOrbitUnder K (Representation.abelianizationUnipotent R a).asGroupHom :=
  hasFiniteConjugacyOrbitUnder_of_forall_conjugacyClass_eq fun φ hφ ↦
    conjugacyClass_comp_abelianizationUnipotent_of_equiv a (hK φ hφ)

end FiniteOrbitCriterion

section BaseChangePiInt

private def intCastPiHom {ι : Type*} (R : Type*) [Ring R] :
    Multiplicative (ι → ℤ) →* Multiplicative (ι → R) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun v j ↦ (v j : R)
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }

@[simp]
private theorem intCastPiHom_apply {ι : Type*} (R : Type*) [Ring R]
    (v : Multiplicative (ι → ℤ)) (j : ι) :
    (intCastPiHom R v).toAdd j = (v.toAdd j : R) :=
  rfl

private theorem abelianizationEquiv_exists_linearEquiv
    {R G ι : Type*} [CommRing R] [Group G] [Finite ι]
    (eAb : Group.Abelianization G ≃* Multiplicative (ι → ℤ)) (φ : MulAut G) :
    ∃ e : (ι → R) ≃ₗ[R] (ι → R),
      ∀ γ, e ((intCastPiHom R (eAb (.of γ))).toAdd) =
        (intCastPiHom R (eAb (.of (φ γ)))).toAdd := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  let eZ : (ι → ℤ) ≃+ (ι → ℤ) :=
    AddEquiv.toMultiplicative.symm (eAb.symm.trans (φ.abelianizationCongr.trans eAb))
  let eR : (ι → R) ≃ₗ[R] (ι → R) :=
    (TensorProduct.piScalarRight ℤ R R ι).symm ≪≫ₗ
      LinearEquiv.baseChange ℤ R (ι → ℤ) (ι → ℤ) eZ.toIntLinearEquiv ≪≫ₗ
      TensorProduct.piScalarRight ℤ R R ι
  refine ⟨eR, fun γ ↦ ?_⟩
  let a := (eAb (.of γ)).toAdd
  have hpi (v : ι → ℤ) :
      TensorProduct.piScalarRight ℤ R R ι ((1 : R) ⊗ₜ[ℤ] v) = fun j ↦ (v j : R) := by
    simp
  have ha : (intCastPiHom R (eAb (.of γ))).toAdd =
      TensorProduct.piScalarRight ℤ R R ι ((1 : R) ⊗ₜ[ℤ] a) :=
    (hpi a).symm
  have heR : eR (TensorProduct.piScalarRight ℤ R R ι ((1 : R) ⊗ₜ[ℤ] a)) =
      TensorProduct.piScalarRight ℤ R R ι ((1 : R) ⊗ₜ[ℤ] eZ a) := by
    dsimp only [eR]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.baseChange_tmul]
    rfl
  rw [ha, heR, hpi]
  ext j
  simp [eZ, a, intCastPiHom]

private theorem conjugacyClass_comp_abelianizationUnipotent_of_abelianizationEquiv
    {R G ι : Type*} [CommRing R] [Group G] [Finite ι]
    (eAb : Group.Abelianization G ≃* Multiplicative (ι → ℤ)) (φ : MulAut G) :
    let a := (intCastPiHom R).comp (eAb.toMonoidHom.comp (Group.Abelianization.of (G := G)))
    ((Representation.abelianizationUnipotent R a).asGroupHom.comp φ.toMonoidHom).conjugacyClass =
      (Representation.abelianizationUnipotent R a).asGroupHom.conjugacyClass :=
  conjugacyClass_comp_abelianizationUnipotent_of_equiv _
    (abelianizationEquiv_exists_linearEquiv eAb φ)

private theorem hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_abelianizationEquiv
    {R G ι : Type*} [CommRing R] [Group G] [Finite ι]
    (eAb : Group.Abelianization G ≃* Multiplicative (ι → ℤ)) (K : Subgroup (MulAut G)) :
    HasFiniteConjugacyOrbitUnder K
      (Representation.abelianizationUnipotent R
        ((intCastPiHom R).comp
          (eAb.toMonoidHom.comp (Group.Abelianization.of (G := G))))).asGroupHom :=
  hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_equiv _ K fun φ _ ↦
    abelianizationEquiv_exists_linearEquiv eAb φ

end BaseChangePiInt

section MatrixRealization

open Matrix

/-- Block upper unitriangular matrix `(1, v; 0, 1)` on `Option ι`: under `finSuccEquivLast.symm`,
`none` is placed after every `some i`, so `v` sits in the last column `(some i, none)` and row
`none` has `0` at every `some j`. -/
private def unipotentVectorMatrix {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R]
    (v : ι → R) : Matrix (Option ι) (Option ι) R :=
  Matrix.of fun r c ↦ match r, c with
    | none, none => 1
    | none, some _ => 0
    | some i, none => v i
    | some i, some j => if i = j then 1 else 0

private theorem unipotentVectorMatrix_zero {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R] :
    unipotentVectorMatrix R (0 : ι → R) = 1 := by
  ext r c
  rcases r with _ | i <;> rcases c with _ | j <;> simp [unipotentVectorMatrix, Matrix.one_apply]

private theorem unipotentVectorMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (v w : ι → R) :
    unipotentVectorMatrix R v * unipotentVectorMatrix R w = unipotentVectorMatrix R (v + w) := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_option]
  rcases r with _ | i <;> rcases c with _ | j <;>
    simp [unipotentVectorMatrix, Finset.sum_ite_eq', Finset.mem_univ, add_comm]

/-- **Matrix realization of abelianization unipotent actions**: embeds `Multiplicative (ι → R)`
into `GL (Option ι) R` as block upper unitriangular transvections `(I, v; 0, 1)` (with `none`
corresponding to the last coordinate after `some i`). -/
def unipotentVectorMatrixHom (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Multiplicative (ι → R) →* GL (Option ι) R where
  toFun v :=
    { val := Matrix.of fun r c ↦ match r, c with
        | none, none => 1
        | none, some _ => 0
        | some i, none => v.toAdd i
        | some i, some j => if i = j then 1 else 0
      inv := Matrix.of fun r c ↦ match r, c with
        | none, none => 1
        | none, some _ => 0
        | some i, none => -v.toAdd i
        | some i, some j => if i = j then 1 else 0
      val_inv := by
        -- Identify the explicit block matrix literal with `unipotentVectorMatrix` to multiply.
        change unipotentVectorMatrix R v.toAdd * unipotentVectorMatrix R (-v.toAdd) = 1
        rw [unipotentVectorMatrix_mul, add_neg_cancel, unipotentVectorMatrix_zero]
      inv_val := by
        -- Identify the explicit block matrix literal with `unipotentVectorMatrix` to multiply.
        change unipotentVectorMatrix R (-v.toAdd) * unipotentVectorMatrix R v.toAdd = 1
        rw [unipotentVectorMatrix_mul, neg_add_cancel, unipotentVectorMatrix_zero] }
  map_one' := Units.ext <| by
    -- Identify the explicit block matrix literal with `unipotentVectorMatrix R 0`.
    change unipotentVectorMatrix R (0 : ι → R) = 1
    exact unipotentVectorMatrix_zero R
  map_mul' u v := Units.ext <| by
    -- Identify the explicit block matrix literals with `unipotentVectorMatrix`.
    change unipotentVectorMatrix R (u.toAdd + v.toAdd) =
      unipotentVectorMatrix R u.toAdd * unipotentVectorMatrix R v.toAdd
    exact (unipotentVectorMatrix_mul R u.toAdd v.toAdd).symm

@[simp]
theorem unipotentVectorMatrixHom_apply_none_none {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (v : Multiplicative (ι → R)) :
    ((unipotentVectorMatrixHom R ι v : Matrix (Option ι) (Option ι) R) none none) = 1 :=
  (rfl)

@[simp]
theorem unipotentVectorMatrixHom_apply_none_some {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (v : Multiplicative (ι → R)) (j : ι) :
    ((unipotentVectorMatrixHom R ι v : Matrix (Option ι) (Option ι) R) none (some j)) = 0 :=
  (rfl)

@[simp]
theorem unipotentVectorMatrixHom_apply_some_none {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (v : Multiplicative (ι → R)) (i : ι) :
    ((unipotentVectorMatrixHom R ι v : Matrix (Option ι) (Option ι) R) (some i) none) =
      v.toAdd i :=
  (rfl)

@[simp]
theorem unipotentVectorMatrixHom_apply_some_some {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (v : Multiplicative (ι → R)) (i j : ι) :
    ((unipotentVectorMatrixHom R ι v : Matrix (Option ι) (Option ι) R) (some i) (some j)) =
      if i = j then 1 else 0 :=
  (rfl)

@[simp]
private theorem units_mapEquiv_reindexAlgEquiv_apply {R m n : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (u : GL m R) (i j : m) :
    ((Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv u : Matrix n n R) (e i) (e j)) =
      (u : Matrix m m R) i j := by
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem unipotentVectorMatrixHom_ofAdd_single {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (i : ι) :
    (unipotentVectorMatrixHom R ι (.ofAdd (Pi.single i 1)) : Matrix (Option ι) (Option ι) R) =
      1 + Matrix.single (some i) none 1 := by
  ext r c
  rcases r with _ | r' <;> rcases c with _ | c' <;>
    simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Pi.single_apply, eq_comm]

private theorem units_mapEquiv_reindexAlgEquiv_unipotentVectorMatrixHom_ofAdd_single
    {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (i : ι) :
    ((Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv
      (unipotentVectorMatrixHom R ι (.ofAdd (Pi.single i 1))) : Matrix (Fin n) (Fin n) R)) =
      1 + Matrix.single (e (some i)) (e none) 1 := by
  ext r c
  rcases e.surjective r with ⟨r₀, rfl⟩
  rcases e.surjective c with ⟨c₀, rfl⟩
  rw [units_mapEquiv_reindexAlgEquiv_apply, unipotentVectorMatrixHom_ofAdd_single]
  simp [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

/-- The matrix action `ofGL ((unipotentVectorMatrixHom R ι).comp a)` is equivalent to
`Representation.abelianizationUnipotent R a`. -/
def equivOfGLUnipotentVectorMatrixHom {R G ι : Type*} [CommRing R] [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* Multiplicative (ι → R)) :
    (Representation.ofGL ((unipotentVectorMatrixHom R ι).comp a)).Equiv
      (Representation.abelianizationUnipotent R a) :=
  Representation.Equiv.mk
    { toFun := fun u ↦ (fun i ↦ u (some i), u none)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x r ↦ Option.elim r x.2 x.1
      left_inv := fun u ↦ funext fun r ↦ by rcases r with _ | i <;> rfl
      right_inv := fun ⟨_v, _t⟩ ↦ Prod.ext rfl rfl }
    fun γ ↦ LinearMap.ext fun u ↦ Prod.ext
      (funext fun i ↦ by
        -- Compare the `some i` coordinate of matrix multiplication against `(u.1 i) + u.2 • a γ i`.
        change (Representation.ofGL ((unipotentVectorMatrixHom R ι).comp a) γ u) (some i) =
          u (some i) + u none • (a γ).toAdd i
        rw [Representation.ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_option, MonoidHom.comp_apply]
        simp [Finset.sum_ite_eq, Finset.mem_univ, add_comm, smul_eq_mul, mul_comm])
      (by
        -- Compare the `none` coordinate of matrix multiplication against `u none`.
        change (Representation.ofGL ((unipotentVectorMatrixHom R ι).comp a) γ u) none = u none
        rw [Representation.ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_option, MonoidHom.comp_apply]
        simp)

/-- The reindexed matrix representation along `e : Option ι ≃ Fin n` is equivalent to
`Representation.abelianizationUnipotent R a`. -/
def equivOfGLReindexUnipotent {R G ι : Type*} [CommRing R] [Monoid G] [Fintype ι]
    [DecidableEq ι] {n : ℕ} (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → R)) :
    (Representation.ofGL
      ((Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp
        ((unipotentVectorMatrixHom R ι).comp a))).Equiv
      (Representation.abelianizationUnipotent R a) :=
  (Representation.equivOfGLReindex e ((unipotentVectorMatrixHom R ι).comp a)).trans
    (equivOfGLUnipotentVectorMatrixHom a)

private theorem conjugacyClass_comp_reindex_unipotentVectorMatrixHom_eq
    {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (eAb : Group.Abelianization G ≃* Multiplicative (ι → ℤ))
    (φ : MulAut G) :
    let a := (intCastPiHom R).comp (eAb.toMonoidHom.comp (Group.Abelianization.of (G := G)))
    let ρ := (Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp
      ((unipotentVectorMatrixHom R ι).comp a)
    (ρ.comp φ.toMonoidHom).conjugacyClass = ρ.conjugacyClass := by
  intro a ρ
  obtain ⟨eL, heL⟩ := abelianizationEquiv_exists_linearEquiv (R := R) eAb φ
  have h1 : Nonempty (Representation.Equiv (Representation.ofGL (ρ.comp φ.toMonoidHom))
      ((Representation.abelianizationUnipotent R a).comp φ.toMonoidHom)) :=
    ⟨Representation.Equiv.mk (equivOfGLReindexUnipotent e a).toLinearEquiv fun g ↦
      LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.ofGL_apply,
          MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← Representation.ofGL_apply]
        exact (equivOfGLReindexUnipotent e a).toIntertwiningMap.isIntertwining _ _ (φ g) v⟩
  have h2 : Nonempty (Representation.Equiv
      ((Representation.abelianizationUnipotent R a).comp φ.toMonoidHom)
      (Representation.abelianizationUnipotent R a)) :=
    ⟨Representation.abelianizationUnipotent.equivOfLinearEquiv a
      (φ := φ.toMonoidHom) (a' := a) eL heL⟩
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  exact Representation.nonempty_equiv_ofGL_iff_conjugacyClass_eq.mp
    ⟨(e1.trans e2).trans (equivOfGLReindexUnipotent e a).symm⟩

private theorem isNilpotent_ofGL_reindex_unipotentVectorMatrixHom_sub_one
    {R G ι : Type*} [CommRing R] [Monoid G] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → R)) (γ : G) :
    let ρ := (Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp
      ((unipotentVectorMatrixHom R ι).comp a)
    IsNilpotent (Representation.ofGL ρ γ - 1) := by
  intro ρ
  let f := equivOfGLReindexUnipotent e a
  refine ⟨2, LinearMap.ext fun u ↦ f.injective ?_⟩
  have hf_sub (v : Fin n → R) :
      f.toLinearEquiv ((Representation.ofGL ρ γ - 1) v) =
        (Representation.abelianizationUnipotent R a γ - 1) (f.toLinearEquiv v) := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub]
    exact congrArg (· - f.toLinearEquiv v) (f.toIntertwiningMap.isIntertwining _ _ γ v)
  rw [sq, mul_apply_eq_comp, hf_sub, hf_sub, ← mul_apply_eq_comp,
    Representation.abelianizationUnipotent_sub_one_mul_sub_one, LinearMap.zero_apply,
    LinearMap.zero_apply, map_zero]

private theorem isNilpotent_reindex_unipotentVectorMatrixHom_sub_one
    {R G ι : Type*} [CommRing R] [Monoid G] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → R)) (γ : G) :
    let ρ := (Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp
      ((unipotentVectorMatrixHom R ι).comp a)
    IsNilpotent ((ρ γ : Matrix (Fin n) (Fin n) R) - 1) := by
  intro ρ
  obtain ⟨k, hk⟩ := isNilpotent_ofGL_reindex_unipotentVectorMatrixHom_sub_one e a γ
  rw [Representation.ofGL_apply] at hk
  refine ⟨k, (Matrix.toLinAlgEquiv' (R := R) (n := Fin n)).injective ?_⟩
  rw [map_pow, map_sub, map_one, map_zero]
  exact hk

private theorem infinite_range_reindex_unipotentVectorMatrixHom
    {R G ι : Type*} [CommRing R] [CharZero R] [Group G] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → R))
    (γ : G) (i₀ : ι) (hγ : (a γ).toAdd i₀ = 1) :
    Set.Infinite (Set.range
      ((Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp
        ((unipotentVectorMatrixHom R ι).comp a))) := by
  let f : ℤ → G := fun m ↦ γ ^ m
  have hinj : Function.Injective (fun m : ℤ ↦
      ((Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp
        ((unipotentVectorMatrixHom R ι).comp a)) (f m)) := by
    intro m₁ m₂ h
    have hentry := congrArg
      (fun u : GL (Fin n) R ↦ (u : Matrix (Fin n) (Fin n) R) (e (some i₀)) (e none)) h
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      units_mapEquiv_reindexAlgEquiv_apply, unipotentVectorMatrixHom_apply_some_none] at hentry
    have hm (m : ℤ) : (a (f m)).toAdd i₀ = (m : R) := by
      simp [f, map_zpow, toAdd_zpow, hγ]
    rw [hm m₁, hm m₂] at hentry
    exact Int.cast_injective hentry
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨m, rfl⟩
    exact ⟨f m, rfl⟩)

private theorem not_isSemisimpleRepresentation_ofGL_reindex_unipotentVectorMatrixHom
    {k G ι : Type*} [Field k] [Monoid G] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → k)) (ha : a ≠ 1) :
    ¬(Representation.ofGL
      ((Units.mapEquiv (Matrix.reindexAlgEquiv k k e).toMulEquiv).toMonoidHom.comp
        ((unipotentVectorMatrixHom k ι).comp a))).IsSemisimpleRepresentation := by
  rw [(equivOfGLReindexUnipotent e a).isSemisimpleRepresentation_iff,
    Representation.isSemisimpleRepresentation_abelianizationUnipotent_iff]
  exact ha

private theorem socleFiltration_two_ofGL_reindex_unipotentVectorMatrixHom_eq_top
    {k G ι : Type*} [Field k] [Monoid G] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → k)) :
    (Representation.ofGL
      ((Units.mapEquiv (Matrix.reindexAlgEquiv k k e).toMulEquiv).toMonoidHom.comp
        ((unipotentVectorMatrixHom k ι).comp a))).socleFiltration 2 = ⊤ :=
  ((equivOfGLReindexUnipotent e a).socleFiltration_eq_top_iff 2).mpr
    (Representation.socleFiltration_two_abelianizationUnipotent_eq_top _)

end MatrixRealization

section FreeGroupUnipotent

private def freeGroupAbelianizationEquiv (N : ℕ) :
    Group.Abelianization (FreeGroup (Fin N)) ≃* Multiplicative (Fin N → ℤ) :=
  (FreeGroupBasis.ofFreeGroup (Fin N)).abelianizationBasis.equivFun.toAddEquiv.toMultiplicativeRight

@[simp]
private theorem freeGroupAbelianizationEquiv_of {N : ℕ} (i : Fin N) :
    freeGroupAbelianizationEquiv N (.of (FreeGroup.of i)) = .ofAdd (Pi.single i (1 : ℤ)) := by
  ext j
  -- Unfold `freeGroupAbelianizationEquiv` to evaluate `abelianizationBasis.equivFun` on basis `i`.
  change (FreeGroupBasis.ofFreeGroup (Fin N)).abelianizationBasis.equivFun
    (Additive.ofMul (.of (FreeGroup.of i))) j = Pi.single (M := fun _ ↦ ℤ) i 1 j
  rw [← FreeGroupBasis.ofFreeGroup_apply i, ← FreeGroupBasis.abelianizationBasis_apply,
    Module.Basis.equivFun_self]
  simp only [Pi.single_apply, eq_comm]

/-- **Abelianization homomorphism on a finite-rank free group**: sends the generator
`FreeGroup.of i` to the standard basis vector `eᵢ : Fin N → R`. -/
def freeGroupAbelianizationHom (N : ℕ) (R : Type*) [CommRing R] :
    FreeGroup (Fin N) →* Multiplicative (Fin N → R) :=
  (intCastPiHom R).comp ((freeGroupAbelianizationEquiv N).toMonoidHom.comp
    (Group.Abelianization.of (G := FreeGroup (Fin N))))

@[simp]
theorem freeGroupAbelianizationHom_of {N : ℕ} {R : Type*} [CommRing R] (i : Fin N) :
    freeGroupAbelianizationHom N R (FreeGroup.of i) = .ofAdd (Pi.single i 1) := by
  ext j
  simp [freeGroupAbelianizationHom, Pi.single_apply]

/-- The abelianization unipotent representation
`abelianizationUnipotent R (freeGroupAbelianizationHom N R)` has conjugacy class fixed by every
automorphism of `FreeGroup (Fin N)`. -/
theorem conjugacyClass_comp_abelianizationUnipotent_freeGroup_eq (N : ℕ) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin N))) :
    ((Representation.abelianizationUnipotent R (freeGroupAbelianizationHom N R)).asGroupHom.comp
        φ.toMonoidHom).conjugacyClass =
      (Representation.abelianizationUnipotent R
        (freeGroupAbelianizationHom N R)).asGroupHom.conjugacyClass :=
  conjugacyClass_comp_abelianizationUnipotent_of_abelianizationEquiv
    (freeGroupAbelianizationEquiv N) φ

/-- The abelianization unipotent representation of `FreeGroup (Fin N)` has finite (in fact
singleton) conjugacy orbit under the entire automorphism group. -/
theorem hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_freeGroup (N : ℕ) (R : Type*)
    [CommRing R] :
    HasFiniteConjugacyOrbitUnder (⊤ : Subgroup (MulAut (FreeGroup (Fin N))))
      (Representation.abelianizationUnipotent R (freeGroupAbelianizationHom N R)).asGroupHom :=
  hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_abelianizationEquiv
    (freeGroupAbelianizationEquiv N) ⊤

/-- **Unipotent representation of `FreeGroup (Fin N)` in `GL (Fin (N + 1)) R` factoring through
abelianization**: sends `FreeGroup.of i` to the upper unitriangular transvection
`1 + Matrix.single i.castSucc (Fin.last N) 1`. -/
def freeGroupUnipotent (N : ℕ) (R : Type*) [CommRing R] :
    FreeGroup (Fin N) →* GL (Fin (N + 1)) R :=
  (Units.mapEquiv (Matrix.reindexAlgEquiv R _ finSuccEquivLast.symm).toMulEquiv).toMonoidHom.comp
    ((unipotentVectorMatrixHom R (Fin N)).comp (freeGroupAbelianizationHom N R))

/-- The representation `Representation.ofGL (freeGroupUnipotent N R)` is equivalent to
`Representation.abelianizationUnipotent R (freeGroupAbelianizationHom N R)`. -/
def equivOfGLFreeGroupUnipotent (N : ℕ) (R : Type*) [CommRing R] :
    (Representation.ofGL (freeGroupUnipotent N R)).Equiv
      (Representation.abelianizationUnipotent R (freeGroupAbelianizationHom N R)) :=
  equivOfGLReindexUnipotent finSuccEquivLast.symm (freeGroupAbelianizationHom N R)

/-- On the generator `FreeGroup.of i`, `freeGroupUnipotent N R` is the upper unitriangular
elementary transvection `I + E_{i, N}`. -/
@[simp]
theorem freeGroupUnipotent_of {N : ℕ} {R : Type*} [CommRing R] (i : Fin N) :
    (freeGroupUnipotent N R (FreeGroup.of i) : Matrix (Fin (N + 1)) (Fin (N + 1)) R) =
      1 + Matrix.single i.castSucc (Fin.last N) 1 := by
  rw [freeGroupUnipotent, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply,
    freeGroupAbelianizationHom_of,
    units_mapEquiv_reindexAlgEquiv_unipotentVectorMatrixHom_ofAdd_single]
  simp

/-- Every matrix operator in `freeGroupUnipotent N R` satisfies `(ρ γ - 1)` nilpotent. -/
theorem isNilpotent_freeGroupUnipotent_sub_one (N : ℕ) (R : Type*) [CommRing R]
    (γ : FreeGroup (Fin N)) :
    IsNilpotent ((freeGroupUnipotent N R γ : Matrix (Fin (N + 1)) (Fin (N + 1)) R) - 1) :=
  isNilpotent_reindex_unipotentVectorMatrixHom_sub_one finSuccEquivLast.symm
    (freeGroupAbelianizationHom N R) γ

/-- Every linear operator in `Representation.ofGL (freeGroupUnipotent N R)` is unipotent. -/
theorem isNilpotent_ofGL_freeGroupUnipotent_sub_one (N : ℕ) (R : Type*) [CommRing R]
    (γ : FreeGroup (Fin N)) :
    IsNilpotent (Representation.ofGL (freeGroupUnipotent N R) γ - 1) :=
  isNilpotent_ofGL_reindex_unipotentVectorMatrixHom_sub_one finSuccEquivLast.symm
    (freeGroupAbelianizationHom N R) γ

/-- The conjugacy class of `freeGroupUnipotent N R` is fixed by every automorphism of
`FreeGroup (Fin N)`. -/
theorem conjugacyClass_comp_freeGroupUnipotent_eq (N : ℕ) (R : Type*) [CommRing R]
    (φ : MulAut (FreeGroup (Fin N))) :
    ((freeGroupUnipotent N R).comp φ.toMonoidHom).conjugacyClass =
      (freeGroupUnipotent N R).conjugacyClass :=
  conjugacyClass_comp_reindex_unipotentVectorMatrixHom_eq finSuccEquivLast.symm
    (freeGroupAbelianizationEquiv N) φ

/-- `freeGroupUnipotent N R` has finite (in fact singleton) conjugacy orbit under the entire
automorphism group `⊤ : Subgroup (MulAut (FreeGroup (Fin N)))`. -/
theorem hasFiniteConjugacyOrbitUnder_freeGroupUnipotent (N : ℕ) (R : Type*) [CommRing R] :
    HasFiniteConjugacyOrbitUnder (⊤ : Subgroup (MulAut (FreeGroup (Fin N))))
      (freeGroupUnipotent N R) :=
  hasFiniteConjugacyOrbitUnder_of_forall_conjugacyClass_eq fun φ _ ↦
    conjugacyClass_comp_freeGroupUnipotent_eq N R φ

/-- In characteristic zero with `1 ≤ N`, `freeGroupUnipotent N R` has infinite image. -/
theorem infinite_range_freeGroupUnipotent {N : ℕ} {R : Type*} [CommRing R] [CharZero R]
    (hN : 1 ≤ N) : Set.Infinite (Set.range (freeGroupUnipotent N R)) :=
  infinite_range_reindex_unipotentVectorMatrixHom finSuccEquivLast.symm
    (freeGroupAbelianizationHom N R) (FreeGroup.of ⟨0, hN⟩) ⟨0, hN⟩ (by simp)

/-- Over any field of rank `1 ≤ N`, `freeGroupUnipotent N k` is not semisimple. -/
theorem not_isSemisimpleRepresentation_ofGL_freeGroupUnipotent {N : ℕ} {k : Type*} [Field k]
    (hN : 1 ≤ N) : ¬(Representation.ofGL (freeGroupUnipotent N k)).IsSemisimpleRepresentation := by
  refine not_isSemisimpleRepresentation_ofGL_reindex_unipotentVectorMatrixHom finSuccEquivLast.symm
    (freeGroupAbelianizationHom N k) fun h ↦ ?_
  have h1 := congrArg (fun a : FreeGroup (Fin N) →* Multiplicative (Fin N → k) ↦
    (a (FreeGroup.of ⟨0, hN⟩)).toAdd ⟨0, hN⟩) h
  simp at h1

/-- Over any field, the ascending socle filtration of `freeGroupUnipotent N k` reaches `⊤` by step
`2`. -/
@[simp]
theorem socleFiltration_two_ofGL_freeGroupUnipotent_eq_top (N : ℕ) (k : Type*) [Field k] :
    (Representation.ofGL (freeGroupUnipotent N k)).socleFiltration 2 = ⊤ :=
  socleFiltration_two_ofGL_reindex_unipotentVectorMatrixHom_eq_top finSuccEquivLast.symm
    (freeGroupAbelianizationHom N k)

end FreeGroupUnipotent

section OrientableSurfaceUnipotent

open SurfaceGroup

/-- **Abelianization homomorphism on a closed orientable surface group** `S⁺(g, 0)` into
`Fin g ⊕ Fin g → R`. -/
def orientableAbelianizationHom (g : ℕ) (R : Type*) [CommRing R] :
    Orientable g 0 →* Multiplicative (Fin g ⊕ Fin g → R) :=
  (intCastPiHom R).comp ((Orientable.closedAbelianizationEquiv g).toMonoidHom.comp
    (Group.Abelianization.of (G := Orientable g 0)))

@[simp]
theorem orientableAbelianizationHom_a {g : ℕ} {R : Type*} [CommRing R] (i : Fin g) :
    orientableAbelianizationHom g R (Orientable.a g 0 i) = .ofAdd (Pi.single (.inl i) 1) := by
  ext j
  simp [orientableAbelianizationHom, Pi.single_apply]

@[simp]
theorem orientableAbelianizationHom_b {g : ℕ} {R : Type*} [CommRing R] (i : Fin g) :
    orientableAbelianizationHom g R (Orientable.b g 0 i) = .ofAdd (Pi.single (.inr i) 1) := by
  ext j
  simp [orientableAbelianizationHom, Pi.single_apply]

/-- The abelianization unipotent representation
`abelianizationUnipotent R (orientableAbelianizationHom g R)` has conjugacy class fixed by every
automorphism of `Orientable g 0`. -/
theorem conjugacyClass_comp_abelianizationUnipotent_orientable_eq (g : ℕ) (R : Type*) [CommRing R]
    (φ : MulAut (Orientable g 0)) :
    ((Representation.abelianizationUnipotent R (orientableAbelianizationHom g R)).asGroupHom.comp
        φ.toMonoidHom).conjugacyClass =
      (Representation.abelianizationUnipotent R
        (orientableAbelianizationHom g R)).asGroupHom.conjugacyClass :=
  conjugacyClass_comp_abelianizationUnipotent_of_abelianizationEquiv
    (Orientable.closedAbelianizationEquiv g) φ

/-- The abelianization unipotent representation of `Orientable g 0` has finite (in fact singleton)
conjugacy orbit under `Orientable.pureMappingClassAut g 0`. -/
theorem hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_orientable (g : ℕ) (R : Type*)
    [CommRing R] :
    HasFiniteConjugacyOrbitUnder (Orientable.pureMappingClassAut g 0)
      (Representation.abelianizationUnipotent R (orientableAbelianizationHom g R)).asGroupHom :=
  hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_abelianizationEquiv
    (Orientable.closedAbelianizationEquiv g) (Orientable.pureMappingClassAut g 0)

private def equivOptionSumFin (g : ℕ) : Option (Fin g ⊕ Fin g) ≃ Fin (2 * g + 1) :=
  (Equiv.optionCongr (finSumFinEquiv.trans (finCongr (two_mul g).symm))).trans
    finSuccEquivLast.symm

/-- **Unipotent representation of the closed orientable surface group `S⁺(g, 0)` in
`GL (Fin (2 * g + 1)) R` factoring through abelianization**: sends generators to upper
unitriangular transvections with non-diagonal entry in the last column. -/
def orientableUnipotent (g : ℕ) (R : Type*) [CommRing R] :
    Orientable g 0 →* GL (Fin (2 * g + 1)) R :=
  (Units.mapEquiv (Matrix.reindexAlgEquiv R _ (equivOptionSumFin g)).toMulEquiv).toMonoidHom.comp
    ((unipotentVectorMatrixHom R (Fin g ⊕ Fin g)).comp (orientableAbelianizationHom g R))

/-- The representation `Representation.ofGL (orientableUnipotent g R)` is equivalent to
`Representation.abelianizationUnipotent R (orientableAbelianizationHom g R)`. -/
def equivOfGLOrientableUnipotent (g : ℕ) (R : Type*) [CommRing R] :
    (Representation.ofGL (orientableUnipotent g R)).Equiv
      (Representation.abelianizationUnipotent R (orientableAbelianizationHom g R)) :=
  equivOfGLReindexUnipotent (equivOptionSumFin g) (orientableAbelianizationHom g R)

/-- On the generator `Orientable.a g 0 i`, `orientableUnipotent g R` is the upper unitriangular
elementary transvection
`1 + Matrix.single ((Fin.castAdd g i).cast (two_mul g).symm).castSucc (Fin.last (2 * g)) 1`. -/
@[simp]
theorem orientableUnipotent_a {g : ℕ} {R : Type*} [CommRing R] (i : Fin g) :
    (orientableUnipotent g R (Orientable.a g 0 i) : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) R) =
      1 + Matrix.single ((Fin.castAdd g i).cast (two_mul g).symm).castSucc (Fin.last (2 * g))
        1 := by
  rw [orientableUnipotent, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply,
    orientableAbelianizationHom_a,
    units_mapEquiv_reindexAlgEquiv_unipotentVectorMatrixHom_ofAdd_single]
  simp [equivOptionSumFin]

/-- On the generator `Orientable.b g 0 i`, `orientableUnipotent g R` is the upper unitriangular
elementary transvection
`1 + Matrix.single ((Fin.natAdd g i).cast (two_mul g).symm).castSucc (Fin.last (2 * g)) 1`. -/
@[simp]
theorem orientableUnipotent_b {g : ℕ} {R : Type*} [CommRing R] (i : Fin g) :
    (orientableUnipotent g R (Orientable.b g 0 i) : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) R) =
      1 + Matrix.single ((Fin.natAdd g i).cast (two_mul g).symm).castSucc (Fin.last (2 * g))
        1 := by
  rw [orientableUnipotent, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply,
    orientableAbelianizationHom_b,
    units_mapEquiv_reindexAlgEquiv_unipotentVectorMatrixHom_ofAdd_single]
  simp [equivOptionSumFin]

/-- Every matrix operator in `orientableUnipotent g R` satisfies `(ρ γ - 1)` nilpotent. -/
theorem isNilpotent_orientableUnipotent_sub_one (g : ℕ) (R : Type*) [CommRing R]
    (γ : Orientable g 0) :
    IsNilpotent ((orientableUnipotent g R γ : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) R) - 1) :=
  isNilpotent_reindex_unipotentVectorMatrixHom_sub_one (equivOptionSumFin g)
    (orientableAbelianizationHom g R) γ

/-- Every linear operator in `Representation.ofGL (orientableUnipotent g R)` is unipotent. -/
theorem isNilpotent_ofGL_orientableUnipotent_sub_one (g : ℕ) (R : Type*) [CommRing R]
    (γ : Orientable g 0) :
    IsNilpotent (Representation.ofGL (orientableUnipotent g R) γ - 1) :=
  isNilpotent_ofGL_reindex_unipotentVectorMatrixHom_sub_one (equivOptionSumFin g)
    (orientableAbelianizationHom g R) γ

/-- The conjugacy class of `orientableUnipotent g R` is fixed by every automorphism of
`Orientable g 0`. -/
theorem conjugacyClass_comp_orientableUnipotent_eq (g : ℕ) (R : Type*) [CommRing R]
    (φ : MulAut (Orientable g 0)) :
    ((orientableUnipotent g R).comp φ.toMonoidHom).conjugacyClass =
      (orientableUnipotent g R).conjugacyClass :=
  conjugacyClass_comp_reindex_unipotentVectorMatrixHom_eq (equivOptionSumFin g)
    (Orientable.closedAbelianizationEquiv g) φ

/-- `orientableUnipotent g R` has finite (in fact singleton) conjugacy orbit under the pure mapping
class group `Orientable.pureMappingClassAut g 0`. -/
theorem hasFiniteConjugacyOrbitUnder_orientableUnipotent (g : ℕ) (R : Type*) [CommRing R] :
    HasFiniteConjugacyOrbitUnder (Orientable.pureMappingClassAut g 0)
      (orientableUnipotent g R) :=
  hasFiniteConjugacyOrbitUnder_of_forall_conjugacyClass_eq fun φ _ ↦
    conjugacyClass_comp_orientableUnipotent_eq g R φ

/-- In characteristic zero with `1 ≤ g`, `orientableUnipotent g R` has infinite image. -/
theorem infinite_range_orientableUnipotent {g : ℕ} {R : Type*} [CommRing R] [CharZero R]
    (hg : 1 ≤ g) : Set.Infinite (Set.range (orientableUnipotent g R)) :=
  infinite_range_reindex_unipotentVectorMatrixHom (equivOptionSumFin g)
    (orientableAbelianizationHom g R) (Orientable.a g 0 ⟨0, hg⟩) (.inl ⟨0, hg⟩) (by simp)

/-- Over any field with `1 ≤ g`, `orientableUnipotent g k` is not semisimple. -/
theorem not_isSemisimpleRepresentation_ofGL_orientableUnipotent {g : ℕ} {k : Type*} [Field k]
    (hg : 1 ≤ g) : ¬(Representation.ofGL (orientableUnipotent g k)).IsSemisimpleRepresentation := by
  refine not_isSemisimpleRepresentation_ofGL_reindex_unipotentVectorMatrixHom (equivOptionSumFin g)
    (orientableAbelianizationHom g k) fun h ↦ ?_
  have h1 := congrArg (fun a : Orientable g 0 →* Multiplicative (Fin g ⊕ Fin g → k) ↦
    (a (Orientable.a g 0 ⟨0, hg⟩)).toAdd (.inl ⟨0, hg⟩)) h
  simp at h1

/-- Over any field, the ascending socle filtration of `orientableUnipotent g k` reaches `⊤` by step
`2`. -/
@[simp]
theorem socleFiltration_two_ofGL_orientableUnipotent_eq_top (g : ℕ) (k : Type*) [Field k] :
    (Representation.ofGL (orientableUnipotent g k)).socleFiltration 2 = ⊤ :=
  socleFiltration_two_ofGL_reindex_unipotentVectorMatrixHom_eq_top (equivOptionSumFin g)
    (orientableAbelianizationHom g k)

end OrientableSurfaceUnipotent

section NonCharacteristicCounterexample

open SurfaceGroup

private theorem quotient_spanSingleton_asGroupHom_eq_one_iff
    {R G H : Type*} [CommRing R] [Group G] [AddCommGroup H] [Module R H]
    (a : G →* Multiplicative H) (u₀ : H) (γ : G) :
    let ρ := Representation.abelianizationUnipotent R a
    let L : Subrepresentation ρ :=
      Subrepresentation.spanSingleton (u₀, (0 : R))
        fun _ ↦ ⟨1, Prod.ext (by simp [ρ]) (by simp [ρ])⟩
    L.quotient.asGroupHom γ = 1 ↔ ∃ c : R, c • u₀ = (a γ).toAdd := by
  intro ρ L
  constructor
  · intro h1
    have h01 := congrArg
      (fun u : (Module.End R ((H × R) ⧸ L.toSubmodule))ˣ ↦ u.val (L.toSubmodule.mkQ (0, 1))) h1
    -- Express equality of quotient automorphisms on `mkQ (0, 1)` directly via `mkQ (ρ γ (0, 1))`.
    change L.toSubmodule.mkQ (ρ γ (0, 1)) = L.toSubmodule.mkQ (0, 1) at h01
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Subrepresentation.toSubmodule_spanSingleton, Submodule.mem_span_singleton] at h01
    obtain ⟨c, hc⟩ := h01
    exact ⟨c, by simpa [ρ] using congrArg Prod.fst hc⟩
  · rintro ⟨c, hc⟩
    apply Units.ext
    apply LinearMap.ext
    intro q
    obtain ⟨⟨v, t⟩, rfl⟩ := L.toSubmodule.mkQ_surjective q
    -- Reduce triviality on the quotient class of `(v, t)` to `ρ γ (v, t) - (v, t) ∈ L`.
    change L.toSubmodule.mkQ (ρ γ (v, t)) = L.toSubmodule.mkQ (v, t)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Subrepresentation.toSubmodule_spanSingleton, Submodule.mem_span_singleton]
    refine ⟨t * c, Prod.ext ?_ (by simp [ρ])⟩
    simpa [ρ, smul_smul] using congrArg (fun u ↦ t • u) hc

/-- Under the handle transvection `a₀ ↦ b₀ ^ m * a₀`, the element `b₀ ^ (-n) * a₀` maps in the
abelianization to `(m - n) • e_{b₀} + e_{a₀}`. -/
theorem orientableAbelianizationHom_handleTransvectionAut
    {g : ℕ} (hg : 0 < g) (R : Type*) [CommRing R] (m n : ℤ) :
    (orientableAbelianizationHom g R
      (Orientable.handleTransvectionAut g hg m
        ((Orientable.b g 0 ⟨0, hg⟩) ^ (-n) * Orientable.a g 0 ⟨0, hg⟩))).toAdd =
      ((m - n : ℤ) : R) • Pi.single (.inr ⟨0, hg⟩) (1 : R) +
        Pi.single (.inl ⟨0, hg⟩) (1 : R) := by
  simp only [map_mul, map_zpow, Orientable.handleTransvectionAut_b,
    Orientable.handleTransvectionAut_a_self, orientableAbelianizationHom_b,
    orientableAbelianizationHom_a, toAdd_mul, toAdd_zpow, toAdd_ofAdd]
  rw [← add_assoc, ← add_zsmul, add_comm (-n) m, ← sub_eq_add_neg,
    ← Int.cast_smul_eq_zsmul R]

/-- **Non-characteristic quotients do not preserve finite conjugacy orbits.** Over a field of
characteristic zero with `0 < g`, let `L` be the invariant line spanned by
`(Pi.single (.inl 0) 1, 0)` inside `abelianizationUnipotent k (orientableAbelianizationHom g k)`.
Even though `abelianizationUnipotent k (orientableAbelianizationHom g k)` has a singleton conjugacy
orbit under `Orientable.pureMappingClassAut g 0`
(`TauCeti.hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_orientable`), its quotient
`L.quotient` does not: the handle transvections `a₀ ↦ b₀ ^ m * a₀` produce infinitely many distinct
kernels. -/
theorem not_hasFiniteConjugacyOrbitUnder_quotient_abelianizationUnipotent
    {g : ℕ} (hg : 0 < g) (k : Type*) [Field k] [CharZero k] :
    let a := orientableAbelianizationHom g k
    let ρ := Representation.abelianizationUnipotent k a
    let L : Subrepresentation ρ :=
      Subrepresentation.spanSingleton (Pi.single (.inl ⟨0, hg⟩) (1 : k), (0 : k))
        fun _ ↦ ⟨1, Prod.ext (by simp [ρ]) (by simp [ρ])⟩
    ¬HasFiniteConjugacyOrbitUnder (Orientable.pureMappingClassAut g 0) L.quotient.asGroupHom := by
  dsimp only
  set a := orientableAbelianizationHom g k
  set ρ := Representation.abelianizationUnipotent k a
  let L : Subrepresentation ρ :=
    Subrepresentation.spanSingleton (Pi.single (.inl ⟨0, hg⟩) (1 : k), (0 : k))
      fun _ ↦ ⟨1, Prod.ext (by simp [ρ]) (by simp [ρ])⟩
  intro hfin
  have hkerfin := hfin.finite_range_ker_comp
  -- Step 1: Test words `w n = b₀ ^ (-n) * a₀` against handle transvections `m`: `w n` lies in the
  -- pullback kernel under `handleTransvectionAut m` if and only if `m = n`.
  let w : ℤ → Orientable g 0 := fun n ↦
    (Orientable.b g 0 ⟨0, hg⟩) ^ (-n) * Orientable.a g 0 ⟨0, hg⟩
  have hmem_ker_iff (m n : ℤ) :
      w n ∈ (L.quotient.asGroupHom.comp
        (Orientable.handleTransvectionAut g hg m).toMonoidHom).ker ↔ m = n := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    refine (quotient_spanSingleton_asGroupHom_eq_one_iff a (Pi.single (.inl ⟨0, hg⟩) (1 : k))
      (Orientable.handleTransvectionAut g hg m (w n))).trans ?_
    rw [orientableAbelianizationHom_handleTransvectionAut]
    constructor
    · rintro ⟨c, hc⟩
      have hcoord := congrArg (fun f : Fin g ⊕ Fin g → k ↦ f (.inr ⟨0, hg⟩)) hc
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul] at hcoord
      simpa [sub_eq_zero] using hcoord.symm
    · rintro rfl
      refine ⟨1, ?_⟩
      simp
  -- Step 2: Conclude that the pullback kernels along `handleTransvectionAut m` are pairwise
  -- distinct, contradicting finiteness of the set of pullback kernels.
  let kerOf : ℤ → Subgroup (Orientable g 0) := fun m ↦
    (L.quotient.asGroupHom.comp (Orientable.handleTransvectionAut g hg m).toMonoidHom).ker
  have hinj : Function.Injective kerOf := by
    intro m₁ m₂ h
    have hm1 : w m₁ ∈ kerOf m₁ := (hmem_ker_iff m₁ m₁).mpr rfl
    rw [h] at hm1
    exact ((hmem_ker_iff m₂ m₁).mp hm1).symm
  have hsub : Set.range kerOf ⊆
      Set.range fun φ : Orientable.pureMappingClassAut g 0 ↦
        (L.quotient.asGroupHom.comp φ.val.toMonoidHom).ker := by
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨Orientable.handleTransvectionAut g hg m,
      by simp [Orientable.pureMappingClassAut_zero]⟩, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hsub hkerfin

end NonCharacteristicCounterexample

end TauCeti
