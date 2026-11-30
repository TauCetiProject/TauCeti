/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SurfaceGroup.Abelianization
import TauCeti.RepresentationTheory.Intertwining

/-!
# Unipotent representations factoring through abelianization

Given an additive homomorphism `a : G →* Multiplicative H` from a monoid `G` into an `R`-module
`H`, the representation `Representation.abelianizationUnipotent R a` of `G` on `H × R` acts by

`γ • (v, t) = (v + t • (a γ).toAdd, t)`.

Every operator `ρ γ - 1` has square zero, so the representation is unipotent. Whenever `a ≠ 1` over
a field `k`, the invariant hyperplane `H × 0` has no invariant complement: `ρ` is non-semisimple
with socle `H × 0` and ascending socle filtration reaching `⊤` at step `2`.

Any group automorphism `φ : MulAut G` that acts on `H` through a linear automorphism
`e : H ≃ₗ[R] H` satisfies `ρ.comp φ ≅ ρ`. Thus every abelianization unipotent representation for
which all automorphisms in a subgroup `K ≤ MulAut G` preserve the `R`-module structure on `H` has a
**singleton** (hence finite) conjugacy orbit under `K`. We instantiate this for:

* free groups `FreeGroup (Fin N)`
  (`freeGroupUnipotent N R : FreeGroup (Fin N) →* GL (Fin (N + 1)) R`) under all of `Aut(F_N)`;
* closed orientable surface groups `S⁺(g, 0)`
  (`orientableUnipotent g R : Orientable g 0 →* GL (Fin (2 * g + 1)) R`) under
  `Orientable.pureMappingClassAut g 0` (= `Aut(S⁺(g, 0))`).

In characteristic zero with `1 ≤ N` (respectively `1 ≤ g`), these representations have infinite
image yet finite conjugacy orbit, and are non-semisimple extensions of trivial representations.

Finally, for `g ≥ 1` and `[Field k] [CharZero k]`, the quotient of the surface-group
abelianization representation by the invariant line `k · (e_{a₁}, 0)` fails to have finite
conjugacy orbit under `Orientable.pureMappingClassAut g 0`: the handle transvections
`a₁ ↦ b₁ ^ m * a₁` (`m ∈ ℤ`) produce pullbacks with pairwise distinct kernels. This witnesses that
quotients by non-characteristic subrepresentations need not preserve finite conjugacy orbits.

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
* `TauCeti.SurfaceGroup.Orientable.handleTransvectionAut`: the Dehn/handle transvection
  automorphism sending `a₀ ↦ b₀ ^ m * a₀` and fixing all other generators.

## Main results

* `Representation.abelianizationUnipotent_sub_one_mul_sub_one`,
  `Representation.isNilpotent_abelianizationUnipotent_sub_one`: unipotency of
  `abelianizationUnipotent`.
* `Representation.isSemisimpleRepresentation_abelianizationUnipotent_iff`,
  `Representation.socle_abelianizationUnipotent_of_ne_one`,
  `Representation.socleFiltration_abelianizationUnipotent_two`: non-semisimplicity and Loewy
  structure.
* `TauCeti.hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_equiv`: finite conjugacy orbit
  whenever automorphisms lift to `H ≃ₗ[R] H`.
* `TauCeti.hasFiniteConjugacyOrbitUnder_freeGroupUnipotent`,
  `TauCeti.infinite_range_freeGroupUnipotent`,
  `TauCeti.not_isSemisimpleRepresentation_ofGL_freeGroupUnipotent`: §12.1 properties for free
  groups.
* `TauCeti.hasFiniteConjugacyOrbitUnder_orientableUnipotent`,
  `TauCeti.infinite_range_orientableUnipotent`,
  `TauCeti.not_isSemisimpleRepresentation_ofGL_orientableUnipotent`: §12.1 properties for closed
  orientable surface groups.
* `TauCeti.not_hasFiniteConjugacyOrbitUnder_quotient_abelianizationUnipotent`: counterexample
  showing a quotient by a non-characteristic invariant line can have infinite conjugacy orbit.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), §1.1 and §2.1.
-/

public section

noncomputable section

section General

namespace Representation

section Monoid

variable (R : Type*) [CommRing R] {G H : Type*} [Monoid G] [AddCommGroup H] [Module R H]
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
    change x.1 + x.2 • (a (γ * δ)).toAdd =
      (x.1 + x.2 • (a δ).toAdd) + x.2 • (a γ).toAdd
    rw [map_mul, toAdd_mul, smul_add, add_assoc, add_comm (x.2 • (a γ).toAdd)]) rfl

variable {R}

@[simp]
theorem abelianizationUnipotent_apply (γ : G) (x : H × R) :
    abelianizationUnipotent R a γ x = (x.1 + x.2 • (a γ).toAdd, x.2) :=
  (rfl)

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

/-- `abelianizationUnipotent R a` acts trivially on the quotient `(H × R) ⧸ (H × 0)`. -/
instance isTrivial_quotient_abelianizationUnipotentSub :
    (abelianizationUnipotentSub R a).quotient.IsTrivial where
  out γ := LinearMap.ext fun x ↦ by
    obtain ⟨⟨v, t⟩, rfl⟩ := (abelianizationUnipotentSub R a).toSubmodule.mkQ_surjective x
    change (abelianizationUnipotentSub R a).toSubmodule.mkQ
        (abelianizationUnipotent R a γ (v, t)) =
      (abelianizationUnipotentSub R a).toSubmodule.mkQ (v, t)
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact sub_self t

end Monoid

section Field

variable {k G H : Type*} [Field k] [Group G] [AddCommGroup H] [Module k H]
  (a : G →* Multiplicative H)

/-- When `a ≠ 1`, the invariant hyperplane `H × 0` admits no invariant complement. -/
theorem abelianizationUnipotent_not_compl_sub_of_ne_one (ha : a ≠ 1)
    (S : Subrepresentation (abelianizationUnipotent k a)) :
    ¬IsCompl (abelianizationUnipotentSub k a) S := by
  intro hcompl
  have hcod : abelianizationUnipotentSub k a ⊔ S = ⊤ := hcompl.codisjoint.eq_top
  have hmem : ((0 : H), (1 : k)) ∈ (abelianizationUnipotentSub k a ⊔ S).toSubmodule := by
    rw [hcod, Subrepresentation.toSubmodule_top]
    exact Submodule.mem_top
  rw [Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, s, hs, hus⟩ := hmem
  have hs2 : s.2 = 1 := by
    have hu2 : u.2 = 0 := hu
    have h2 := congrArg Prod.snd hus
    simpa [hu2] using h2
  obtain ⟨γ, hγ⟩ := DFunLike.ne_iff.mp ha
  have hγ' : (a γ).toAdd ≠ 0 := by simpa using hγ
  have hinv : abelianizationUnipotent k a γ s ∈ S := S.apply_mem_toSubmodule γ hs
  have hsub : abelianizationUnipotent k a γ s - s ∈
      (abelianizationUnipotentSub k a ⊓ S).toSubmodule := by
    refine ⟨?_, S.toSubmodule.sub_mem hinv hs⟩
    change (abelianizationUnipotent k a γ s - s).2 = 0
    simp
  rw [hcompl.disjoint.eq_bot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hsub
  have h1 := congrArg Prod.fst hsub
  change (s.1 + s.2 • (a γ).toAdd - s.1) = 0 at h1
  rw [hs2, one_smul, add_sub_cancel_left] at h1
  exact hγ' h1

/-- `abelianizationUnipotent k a` is semisimple if and only if `a = 1`. -/
theorem isSemisimpleRepresentation_abelianizationUnipotent_iff :
    (abelianizationUnipotent k a).IsSemisimpleRepresentation ↔ a = 1 := by
  constructor
  · intro hsem
    by_contra ha
    obtain ⟨S, hS⟩ := hsem.exists_isCompl (abelianizationUnipotentSub k a)
    exact abelianizationUnipotent_not_compl_sub_of_ne_one a ha S hS
  · intro ha
    have : (abelianizationUnipotent k a).IsTrivial :=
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
  change x.2 ≠ 0 at hx2
  have htop : (abelianizationUnipotent k a).socle = ⊤ := top_unique fun y _ ↦ by
    have hdiff : (y.1 - (y.2 * x.2⁻¹) • x.1, (0 : k)) ∈
        abelianizationUnipotentSub k a := rfl
    have heq : y = (y.2 * x.2⁻¹) • x + (y.1 - (y.2 * x.2⁻¹) • x.1, 0) :=
      Prod.ext (by simp) (by simp [hx2])
    rw [heq]
    exact (abelianizationUnipotent k a).socle.toSubmodule.add_mem
      ((abelianizationUnipotent k a).socle.toSubmodule.smul_mem _ hx) (hsub_le hdiff)
  have hsem : (abelianizationUnipotent k a).IsSemisimpleRepresentation :=
    socle_eq_top_iff.mp htop
  exact ha ((isSemisimpleRepresentation_abelianizationUnipotent_iff a).mp hsem)

/-- The ascending socle filtration of `abelianizationUnipotent k a` always reaches `⊤` by step `2`.
-/
@[simp]
theorem socleFiltration_abelianizationUnipotent_two :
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

/-- **Finite conjugacy orbit criterion for abelianization unipotent representations**: if every
automorphism `φ ∈ K` lifts to a linear automorphism of `H` compatible with `a`, then
`abelianizationUnipotent R a` has finite (in fact singleton) conjugacy orbit under `K`. -/
theorem hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_equiv
    {R G H : Type*} [CommRing R] [Group G] [AddCommGroup H] [Module R H]
    (a : G →* Multiplicative H) (K : Subgroup (MulAut G))
    (hK : ∀ φ ∈ K, ∃ e : H ≃ₗ[R] H, ∀ γ, e (a γ).toAdd = (a (φ γ)).toAdd) :
    HasFiniteConjugacyOrbitUnder K (Representation.abelianizationUnipotent R a).asGroupHom := by
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv
    (Representation.abelianizationUnipotent R a)
    (fun _ : Unit ↦ Representation.abelianizationUnipotent R a) fun φ hφ ↦ ?_
  obtain ⟨e, he⟩ := hK φ hφ
  exact ⟨(), ⟨Representation.abelianizationUnipotent.equivOfLinearEquiv a e he⟩⟩

end FiniteOrbitCriterion

section ExtendPiInt

private def intCastPiAddHom {ι : Type*} (R : Type*) [Ring R] : (ι → ℤ) →+ (ι → R) where
  toFun v j := (v j : R)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private def intCastPiHom {ι : Type*} (R : Type*) [Ring R] :
    Multiplicative (ι → ℤ) →* Multiplicative (ι → R) :=
  AddMonoidHom.toMultiplicative (intCastPiAddHom R)

@[simp]
private theorem intCastPiHom_apply {ι : Type*} (R : Type*) [Ring R]
    (v : Multiplicative (ι → ℤ)) (j : ι) :
    (intCastPiHom R v).toAdd j = (v.toAdd j : R) :=
  rfl

private noncomputable def extendPiIntAddHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (f : (ι → ℤ) →+ (ι → ℤ)) : (ι → R) →ₗ[R] (ι → R) :=
  (Pi.basisFun R ι).constr R fun i j ↦ (f (Pi.single i 1) j : R)

private theorem extendPiIntAddHom_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (f : (ι → ℤ) →+ (ι → ℤ)) (i j : ι) :
    extendPiIntAddHom R f (Pi.single i 1) j = (f (Pi.single i 1) j : R) := by
  have hsingle : Pi.single i (1 : R) = Pi.basisFun R ι i := by
    ext k
    simp [Pi.basisFun_apply, Pi.single_apply]
  rw [extendPiIntAddHom, hsingle, Module.Basis.constr_basis]

private theorem extendPiIntAddHom_intCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (f : (ι → ℤ) →+ (ι → ℤ)) (v : ι → ℤ) :
    extendPiIntAddHom R f (intCastPiAddHom R v) = intCastPiAddHom R (f v) := by
  have hv : v = ∑ i, v i • Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hvR : intCastPiAddHom R v = ∑ i, (v i : R) • Pi.single i (1 : R) := by
    ext j
    simp [intCastPiAddHom, Finset.sum_apply, Pi.single_apply]
  rw [hvR, map_sum]
  ext j
  rw [Finset.sum_apply]
  have hf : f v = ∑ i, v i • f (Pi.single i 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact f.toIntLinearMap.map_smul (v i) (Pi.single i 1)
  rw [hf]
  simp [intCastPiAddHom, extendPiIntAddHom_single, Finset.sum_apply]

private theorem extendPiIntAddHom_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] :
    extendPiIntAddHom R (AddMonoidHom.id (ι → ℤ)) = LinearMap.id := by
  apply (Pi.basisFun R ι).ext
  intro i
  ext j
  have hsingle : Pi.basisFun R ι i = Pi.single i (1 : R) := by
    ext k
    simp [Pi.basisFun_apply, Pi.single_apply]
  rw [hsingle, extendPiIntAddHom_single]
  simp [Pi.single_apply]

private theorem extendPiIntAddHom_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (f g : (ι → ℤ) →+ (ι → ℤ)) :
    extendPiIntAddHom R (f.comp g) = (extendPiIntAddHom R f).comp (extendPiIntAddHom R g) := by
  apply (Pi.basisFun R ι).ext
  intro i
  ext j
  have hsingle : Pi.basisFun R ι i = Pi.single i (1 : R) := by
    ext k
    simp [Pi.basisFun_apply, Pi.single_apply]
  rw [LinearMap.comp_apply, hsingle, extendPiIntAddHom_single]
  have h_eq : extendPiIntAddHom R g (Pi.single i 1) = intCastPiAddHom R (g (Pi.single i 1)) := by
    ext k
    exact extendPiIntAddHom_single R g i k
  rw [h_eq, extendPiIntAddHom_intCast]
  rfl

private noncomputable def extendPiIntAddEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (e : (ι → ℤ) ≃+ (ι → ℤ)) : (ι → R) ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofLinearMap (extendPiIntAddHom R e.toAddMonoidHom)
    (extendPiIntAddHom R e.symm.toAddMonoidHom)
    (by
      rw [← extendPiIntAddHom_comp]
      have h : e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id (ι → ℤ) := by
        ext v; simp
      rw [h, extendPiIntAddHom_id])
    (by
      rw [← extendPiIntAddHom_comp]
      have h : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id (ι → ℤ) := by
        ext v; simp
      rw [h, extendPiIntAddHom_id])

private theorem extendPiIntAddEquiv_intCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [CommRing R] (e : (ι → ℤ) ≃+ (ι → ℤ)) (v : ι → ℤ) :
    extendPiIntAddEquiv R e (intCastPiAddHom R v) = intCastPiAddHom R (e v) :=
  extendPiIntAddHom_intCast R e.toAddMonoidHom v

private theorem hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_abelianizationEquiv
    {R G ι : Type*} [CommRing R] [Group G] [Finite ι]
    (eAb : Group.Abelianization G ≃* Multiplicative (ι → ℤ)) (K : Subgroup (MulAut G)) :
    HasFiniteConjugacyOrbitUnder K
      (Representation.abelianizationUnipotent R
        ((intCastPiHom R).comp
          (eAb.toMonoidHom.comp (Group.Abelianization.of (G := G))))).asGroupHom := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  refine hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_equiv _ K fun φ _ ↦ ?_
  let eZ : (ι → ℤ) ≃+ (ι → ℤ) :=
    { toFun := fun v ↦ (eAb (φ.abelianizationCongr (eAb.symm (.ofAdd v)))).toAdd
      invFun := fun v ↦ (eAb (φ.symm.abelianizationCongr (eAb.symm (.ofAdd v)))).toAdd
      map_add' := fun u v ↦ by simp [ofAdd_add]
      left_inv := fun v ↦ by
        dsimp only
        rw [ofAdd_toAdd, eAb.symm_apply_apply]
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eAb.symm (.ofAdd v))
        rw [← hg]
        change (eAb (φ.symm.abelianizationCongr (φ.abelianizationCongr
          (Group.Abelianization.of g)))).toAdd = v
        rw [Group.abelianizationCongr_of, Group.abelianizationCongr_of, φ.symm_apply_apply]
        change (eAb (QuotientGroup.mk g)).toAdd = v
        rw [hg, eAb.apply_symm_apply, toAdd_ofAdd]
      right_inv := fun v ↦ by
        dsimp only
        rw [ofAdd_toAdd, eAb.symm_apply_apply]
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eAb.symm (.ofAdd v))
        rw [← hg]
        change (eAb (φ.abelianizationCongr (φ.symm.abelianizationCongr
          (Group.Abelianization.of g)))).toAdd = v
        rw [Group.abelianizationCongr_of, Group.abelianizationCongr_of, φ.apply_symm_apply]
        change (eAb (QuotientGroup.mk g)).toAdd = v
        rw [hg, eAb.apply_symm_apply, toAdd_ofAdd] }
  refine ⟨extendPiIntAddEquiv R eZ, fun γ ↦ ?_⟩
  change extendPiIntAddEquiv R eZ (intCastPiAddHom R (eAb (.of γ)).toAdd) =
    intCastPiAddHom R (eAb (.of (φ γ))).toAdd
  rw [extendPiIntAddEquiv_intCast]
  refine congrArg (intCastPiAddHom R) <| congrArg Multiplicative.toAdd ?_
  change eAb (φ.abelianizationCongr (eAb.symm (.ofAdd (eAb (.of γ)).toAdd))) = eAb (.of (φ γ))
  rw [ofAdd_toAdd, eAb.symm_apply_apply, Group.abelianizationCongr_of]

end ExtendPiInt

section MatrixRealization

open Matrix

/-- Block upper unitriangular matrix `(1, v; 0, 1)` on `Option ι`, where `none` is the extra
coordinate. -/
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
into `GL (Option ι) R` as block upper unitriangular transvections. -/
def unipotentVectorMatrixHom (R : Type*) [CommRing R] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Multiplicative (ι → R) →* GL (Option ι) R where
  toFun v :=
    { val := unipotentVectorMatrix R v.toAdd
      inv := unipotentVectorMatrix R (-v.toAdd)
      val_inv := by rw [unipotentVectorMatrix_mul, add_neg_cancel, unipotentVectorMatrix_zero]
      inv_val := by rw [unipotentVectorMatrix_mul, neg_add_cancel, unipotentVectorMatrix_zero] }
  map_one' := Units.ext <| by simp [unipotentVectorMatrix_zero]
  map_mul' _ _ := Units.ext <| by simp [unipotentVectorMatrix_mul]

private theorem unipotentVectorMatrixHom_apply_some_none {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (v : Multiplicative (ι → R)) (i : ι) :
    ((unipotentVectorMatrixHom R ι v : Matrix (Option ι) (Option ι) R) (some i) none) =
      v.toAdd i :=
  rfl

/-- The matrix action `ofGL ((unipotentVectorMatrixHom R ι).comp a)` is equivalent to
`Representation.abelianizationUnipotent R a`. -/
def equivOfGLUnipotentVectorMatrixHom {R G ι : Type*} [CommRing R] [Group G] [Fintype ι]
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
        change (Representation.ofGL ((unipotentVectorMatrixHom R ι).comp a) γ u) (some i) =
          u (some i) + u none • (a γ).toAdd i
        rw [Representation.ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_option, MonoidHom.comp_apply]
        have hnone : ((unipotentVectorMatrixHom R ι (a γ) : Matrix (Option ι) (Option ι) R)
            (some i) none) = (a γ).toAdd i := rfl
        have hsome (j : ι) : ((unipotentVectorMatrixHom R ι (a γ) : Matrix (Option ι) (Option ι) R)
            (some i) (some j)) = if i = j then 1 else 0 := rfl
        simp only [hnone, hsome, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [add_comm, smul_eq_mul, mul_comm])
      (by
        change (Representation.ofGL ((unipotentVectorMatrixHom R ι).comp a) γ u) none = u none
        rw [Representation.ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_option, MonoidHom.comp_apply]
        have hnone : ((unipotentVectorMatrixHom R ι (a γ) : Matrix (Option ι) (Option ι) R)
            none none) = 1 := rfl
        have hsome (j : ι) : ((unipotentVectorMatrixHom R ι (a γ) : Matrix (Option ι) (Option ι) R)
            none (some j)) = 0 := rfl
        simp [hnone, hsome])

/-- Reindexing a matrix representation along an equivalence of finite index sets `e : m ≃ n` yields
an equivalent representation. -/
def equivOfGLReindex {R G m n : Type*} [CommRing R] [Monoid G] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (ρ : G →* GL m R) :
    (Representation.ofGL
      ((Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp ρ)).Equiv
      (Representation.ofGL ρ) :=
  Representation.Equiv.mk (LinearEquiv.funCongrLeft R R e) fun γ ↦ LinearMap.ext fun u ↦
    funext fun i ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
      change (Representation.ofGL _ γ u) (e i) = (Representation.ofGL ρ γ (u ∘ e)) i
      rw [Representation.ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Representation.ofGL_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((Matrix.reindex e e (ρ γ : Matrix m m R)) (e i) (e j)) * u (e j) =
        (ρ γ : Matrix m m R) i j * u (e j)
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- The reindexed matrix representation along `e : Option ι ≃ Fin n` is equivalent to
`Representation.abelianizationUnipotent R a`. -/
def equivOfGLReindexUnipotent {R G ι : Type*} [CommRing R] [Group G] [Fintype ι]
    [DecidableEq ι] {n : ℕ} (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → R)) :
    (Representation.ofGL
      ((Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv).toMonoidHom.comp
        ((unipotentVectorMatrixHom R ι).comp a))).Equiv
      (Representation.abelianizationUnipotent R a) :=
  (equivOfGLReindex e ((unipotentVectorMatrixHom R ι).comp a)).trans
    (equivOfGLUnipotentVectorMatrixHom a)

/-- Lifting finiteness of the conjugacy orbit of `abelianizationUnipotent R a` to its `GL`
realization across any reindexing `e : Option ι ≃ Fin n`. -/
theorem hasFiniteConjugacyOrbitUnder_reindex_unipotentVectorMatrixHom
    {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Option ι ≃ Fin n) (a : G →* Multiplicative (ι → R)) (K : Subgroup (MulAut G))
    (hK : HasFiniteConjugacyOrbitUnder K (Representation.abelianizationUnipotent R a).asGroupHom) :
    HasFiniteConjugacyOrbitUnder K
      ((Units.mapEquiv (Matrix.reindexAlgEquiv R _ e).toMulEquiv).toMonoidHom.comp
        ((unipotentVectorMatrixHom R ι).comp a)) := by
  rw [MulEquiv.hasFiniteConjugacyOrbitUnder_comp_iff, ← hasFiniteConjugacyOrbitUnder_ofGL_iff]
  obtain ⟨S, hS, hcover⟩ :=
    (hasFiniteConjugacyOrbitUnder_asGroupHom_iff_exists_finite_equiv
      (Representation.abelianizationUnipotent R a)).mp hK
  have : Finite S := hS.to_subtype
  refine hasFiniteConjugacyOrbitUnder_asGroupHom_of_finite_equiv
    (Representation.ofGL ((unipotentVectorMatrixHom R ι).comp a))
    (fun σ : S ↦ σ.val) fun φ hφ ↦ ?_
  obtain ⟨σ, hσ, ⟨f⟩⟩ := hcover φ hφ
  exact ⟨⟨σ, hσ⟩, ⟨((equivOfGLUnipotentVectorMatrixHom a).res φ.toMonoidHom).trans f⟩⟩

private theorem equiv_socleFiltration_eq_top_iff {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) (n : ℕ) :
    ρ.socleFiltration n = ⊤ ↔ σ.socleFiltration n = ⊤ := by
  rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
    ← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
    ← e.map_socleFiltration n]
  exact Submodule.map_eq_top_iff.symm

private theorem equiv_isSemisimpleRepresentation_iff {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    ρ.IsSemisimpleRepresentation ↔ σ.IsSemisimpleRepresentation := by
  rw [← Representation.socleFiltration_one_eq_top_iff,
    ← Representation.socleFiltration_one_eq_top_iff, equiv_socleFiltration_eq_top_iff e 1]

end MatrixRealization

section FreeGroupUnipotent

private def freeGroupAbelianizationEquiv (N : ℕ) :
    Group.Abelianization (FreeGroup (Fin N)) ≃* Multiplicative (Fin N → ℤ) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift <| FreeGroup.lift fun i ↦ .ofAdd (Pi.single i 1))
    (AddMonoidHom.toMultiplicativeLeft (Fintype.linearCombination ℤ fun i ↦
      .ofMul (.of (FreeGroup.of i))).toAddMonoidHom)
    (by
      ext i
      simp)
    (by
      refine MonoidHom.toAdditiveRight.injective <| AddMonoidHom.toIntLinearMap_injective <|
        LinearMap.pi_ext fun i x ↦ ?_
      simp [← ofAdd_zsmul, ← Pi.single_mul_right])

@[simp]
private theorem freeGroupAbelianizationEquiv_of {N : ℕ} (i : Fin N) :
    freeGroupAbelianizationEquiv N (.of (FreeGroup.of i)) = .ofAdd (Pi.single i 1) := by
  simp [freeGroupAbelianizationEquiv]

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

/-- **Unipotent representation of `FreeGroup (Fin N)` in `GL (Fin (N + 1)) R` factoring through
abelianization** (§12.1). -/
def freeGroupUnipotent (N : ℕ) (R : Type*) [CommRing R] :
    FreeGroup (Fin N) →* GL (Fin (N + 1)) R :=
  (Units.mapEquiv (Matrix.reindexAlgEquiv R _ (finSuccEquiv N).symm).toMulEquiv).toMonoidHom.comp
    ((unipotentVectorMatrixHom R (Fin N)).comp (freeGroupAbelianizationHom N R))

/-- `freeGroupUnipotent N R` has finite (in fact singleton) conjugacy orbit under the entire
automorphism group `⊤ : Subgroup (MulAut (FreeGroup (Fin N)))`. -/
theorem hasFiniteConjugacyOrbitUnder_freeGroupUnipotent (N : ℕ) (R : Type*) [CommRing R] :
    HasFiniteConjugacyOrbitUnder (⊤ : Subgroup (MulAut (FreeGroup (Fin N))))
      (freeGroupUnipotent N R) := by
  unfold freeGroupUnipotent
  exact hasFiniteConjugacyOrbitUnder_reindex_unipotentVectorMatrixHom (finSuccEquiv N).symm
    (freeGroupAbelianizationHom N R) ⊤
    (hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_abelianizationEquiv
      (freeGroupAbelianizationEquiv N) ⊤)

/-- In characteristic zero with `1 ≤ N`, `freeGroupUnipotent N R` has infinite image. -/
theorem infinite_range_freeGroupUnipotent {N : ℕ} {R : Type*} [CommRing R] [CharZero R]
    (hN : 1 ≤ N) : Set.Infinite (Set.range (freeGroupUnipotent N R)) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let e : Option (Fin N) ≃ Fin (N + 1) := (finSuccEquiv N).symm
  let f : ℤ → FreeGroup (Fin N) := fun m ↦ (FreeGroup.of i₀) ^ m
  have hinj : Function.Injective (fun m : ℤ ↦ freeGroupUnipotent N R (f m)) := by
    intro m₁ m₂ h
    have hentry := congrArg
      (fun u : GL (Fin (N + 1)) R ↦ (u : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
        (e (some i₀)) (e none)) h
    change (Matrix.reindex e e (unipotentVectorMatrixHom R (Fin N)
        (freeGroupAbelianizationHom N R (f m₁)) : Matrix (Option (Fin N)) (Option (Fin N)) R))
        (e (some i₀)) (e none) =
      (Matrix.reindex e e (unipotentVectorMatrixHom R (Fin N)
        (freeGroupAbelianizationHom N R (f m₂)) : Matrix (Option (Fin N)) (Option (Fin N)) R))
        (e (some i₀)) (e none) at hentry
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      unipotentVectorMatrixHom_apply_some_none] at hentry
    have hm (m : ℤ) :
        (freeGroupAbelianizationHom N R (f m)).toAdd i₀ = (m : R) := by
      simp [f, map_zpow, toAdd_zpow]
    rw [hm m₁, hm m₂] at hentry
    exact Int.cast_injective hentry
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨m, rfl⟩
    exact ⟨f m, rfl⟩)

/-- Over any field of rank `1 ≤ N`, `freeGroupUnipotent N k` is not semisimple. -/
theorem not_isSemisimpleRepresentation_ofGL_freeGroupUnipotent {N : ℕ} {k : Type*} [Field k]
    (hN : 1 ≤ N) : ¬(Representation.ofGL (freeGroupUnipotent N k)).IsSemisimpleRepresentation := by
  dsimp only [freeGroupUnipotent]
  rw [equiv_isSemisimpleRepresentation_iff
    (equivOfGLReindexUnipotent (finSuccEquiv N).symm (freeGroupAbelianizationHom N k)),
    Representation.isSemisimpleRepresentation_abelianizationUnipotent_iff]
  intro h
  have h1 := congrArg (fun a : FreeGroup (Fin N) →* Multiplicative (Fin N → k) ↦
    (a (FreeGroup.of ⟨0, hN⟩)).toAdd ⟨0, hN⟩) h
  simp at h1

/-- Over any field, the ascending socle filtration of `freeGroupUnipotent N k` reaches `⊤` by step
`2`. -/
@[simp]
theorem socleFiltration_ofGL_freeGroupUnipotent_two (N : ℕ) (k : Type*) [Field k] :
    (Representation.ofGL (freeGroupUnipotent N k)).socleFiltration 2 = ⊤ := by
  dsimp only [freeGroupUnipotent]
  exact (equiv_socleFiltration_eq_top_iff
    (equivOfGLReindexUnipotent (finSuccEquiv N).symm (freeGroupAbelianizationHom N k)) 2).mpr
    (Representation.socleFiltration_abelianizationUnipotent_two _)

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

private def equivOptionSumFin (g : ℕ) : Option (Fin g ⊕ Fin g) ≃ Fin (2 * g + 1) :=
  (Equiv.optionCongr (finSumFinEquiv.trans (finCongr (two_mul g).symm))).trans
    (finSuccEquiv (2 * g)).symm

/-- **Unipotent representation of the closed orientable surface group `S⁺(g, 0)` in
`GL (Fin (2 * g + 1)) R` factoring through abelianization** (§12.1). -/
def orientableUnipotent (g : ℕ) (R : Type*) [CommRing R] :
    Orientable g 0 →* GL (Fin (2 * g + 1)) R :=
  (Units.mapEquiv (Matrix.reindexAlgEquiv R _ (equivOptionSumFin g)).toMulEquiv).toMonoidHom.comp
    ((unipotentVectorMatrixHom R (Fin g ⊕ Fin g)).comp (orientableAbelianizationHom g R))

/-- `orientableUnipotent g R` has finite (in fact singleton) conjugacy orbit under the pure mapping
class group `Orientable.pureMappingClassAut g 0`. -/
theorem hasFiniteConjugacyOrbitUnder_orientableUnipotent (g : ℕ) (R : Type*) [CommRing R] :
    HasFiniteConjugacyOrbitUnder (Orientable.pureMappingClassAut g 0)
      (orientableUnipotent g R) := by
  unfold orientableUnipotent
  exact hasFiniteConjugacyOrbitUnder_reindex_unipotentVectorMatrixHom (equivOptionSumFin g)
    (orientableAbelianizationHom g R) (Orientable.pureMappingClassAut g 0)
    (hasFiniteConjugacyOrbitUnder_abelianizationUnipotent_of_abelianizationEquiv
      (Orientable.closedAbelianizationEquiv g) (Orientable.pureMappingClassAut g 0))

/-- In characteristic zero with `1 ≤ g`, `orientableUnipotent g R` has infinite image. -/
theorem infinite_range_orientableUnipotent {g : ℕ} {R : Type*} [CommRing R] [CharZero R]
    (hg : 1 ≤ g) : Set.Infinite (Set.range (orientableUnipotent g R)) := by
  let i₀ : Fin g := ⟨0, hg⟩
  let e : Option (Fin g ⊕ Fin g) ≃ Fin (2 * g + 1) := equivOptionSumFin g
  let f : ℤ → Orientable g 0 := fun m ↦ (Orientable.a g 0 i₀) ^ m
  have hinj : Function.Injective (fun m : ℤ ↦ orientableUnipotent g R (f m)) := by
    intro m₁ m₂ h
    have hentry := congrArg
      (fun u : GL (Fin (2 * g + 1)) R ↦ (u : Matrix (Fin (2 * g + 1)) (Fin (2 * g + 1)) R)
        (e (some (.inl i₀))) (e none)) h
    change (Matrix.reindex e e (unipotentVectorMatrixHom R (Fin g ⊕ Fin g)
        (orientableAbelianizationHom g R (f m₁)) :
        Matrix (Option (Fin g ⊕ Fin g)) (Option (Fin g ⊕ Fin g)) R))
        (e (some (.inl i₀))) (e none) =
      (Matrix.reindex e e (unipotentVectorMatrixHom R (Fin g ⊕ Fin g)
        (orientableAbelianizationHom g R (f m₂)) :
        Matrix (Option (Fin g ⊕ Fin g)) (Option (Fin g ⊕ Fin g)) R))
        (e (some (.inl i₀))) (e none) at hentry
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      unipotentVectorMatrixHom_apply_some_none] at hentry
    have hm (m : ℤ) :
        (orientableAbelianizationHom g R (f m)).toAdd (.inl i₀) = (m : R) := by
      simp [f, map_zpow, toAdd_zpow]
    rw [hm m₁, hm m₂] at hentry
    exact Int.cast_injective hentry
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨m, rfl⟩
    exact ⟨f m, rfl⟩)

/-- Over any field with `1 ≤ g`, `orientableUnipotent g k` is not semisimple. -/
theorem not_isSemisimpleRepresentation_ofGL_orientableUnipotent {g : ℕ} {k : Type*} [Field k]
    (hg : 1 ≤ g) : ¬(Representation.ofGL (orientableUnipotent g k)).IsSemisimpleRepresentation := by
  dsimp only [orientableUnipotent]
  rw [equiv_isSemisimpleRepresentation_iff
    (equivOfGLReindexUnipotent (equivOptionSumFin g) (orientableAbelianizationHom g k)),
    Representation.isSemisimpleRepresentation_abelianizationUnipotent_iff]
  intro h
  have h1 := congrArg (fun a : Orientable g 0 →* Multiplicative (Fin g ⊕ Fin g → k) ↦
    (a (Orientable.a g 0 ⟨0, hg⟩)).toAdd (.inl ⟨0, hg⟩)) h
  simp at h1

/-- Over any field, the ascending socle filtration of `orientableUnipotent g k` reaches `⊤` by step
`2`. -/
@[simp]
theorem socleFiltration_ofGL_orientableUnipotent_two (g : ℕ) (k : Type*) [Field k] :
    (Representation.ofGL (orientableUnipotent g k)).socleFiltration 2 = ⊤ := by
  dsimp only [orientableUnipotent]
  exact (equiv_socleFiltration_eq_top_iff
    (equivOfGLReindexUnipotent (equivOptionSumFin g) (orientableAbelianizationHom g k)) 2).mpr
    (Representation.socleFiltration_abelianizationUnipotent_two _)

end OrientableSurfaceUnipotent

section NonCharacteristicCounterexample

/-- If `ρ : G →* K` has finite conjugacy orbit under `H`, then the pullbacks `ρ ∘ φ` (`φ ∈ H`)
have only finitely many distinct kernels. -/
theorem HasFiniteConjugacyOrbitUnder.finite_range_ker_comp
    {G K : Type*} [Group G] [Group K] {H : Subgroup (MulAut G)} {ρ : G →* K}
    (h : HasFiniteConjugacyOrbitUnder H ρ) :
    (Set.range fun φ : H ↦ (ρ.comp φ.val.toMonoidHom).ker).Finite := by
  obtain ⟨S, hS, hcover⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp h
  refine (hS.image MonoidHom.ker).subset ?_
  rintro _ ⟨⟨φ, hφ⟩, rfl⟩
  obtain ⟨σ, hσ, k, hk⟩ := hcover φ hφ
  refine ⟨σ, hσ, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hk x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply] at hx ⊢
  rw [hx, mul_inv_eq_one, mul_eq_left, eq_comm]

namespace SurfaceGroup.Orientable

private def handleTransvectionHom (g : ℕ) (hg : 0 < g) (m : ℤ) :
    Orientable g 0 →* Orientable g 0 :=
  lift
    (fun i ↦ if i = ⟨0, hg⟩ then (b g 0 i) ^ m * a g 0 i else a g 0 i)
    (b g 0)
    Fin.elim0
    (by
      have hcomm :
          (fun i : Fin g ↦
            ((if i = ⟨0, hg⟩ then (b g 0 i) ^ m * a g 0 i else a g 0 i)⁻¹ *
              (b g 0 i)⁻¹ *
              (if i = ⟨0, hg⟩ then (b g 0 i) ^ m * a g 0 i else a g 0 i) * b g 0 i)) =
          (fun i : Fin g ↦ (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i * b g 0 i) := by
        ext i
        split_ifs
        · group
        · rfl
      rw [orientableWord_def, hcomm]
      have hrel := orientableWord_a_b_peripheral g 0
      simpa [orientableWord_def] using hrel)

private theorem handleTransvectionHom_comp_neg (g : ℕ) (hg : 0 < g) (m : ℤ) :
    (handleTransvectionHom g hg m).comp (handleTransvectionHom g hg (-m)) =
      MonoidHom.id (Orientable g 0) := by
  ext i
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    dsimp only [handleTransvectionHom]
    rw [lift_a]
    split_ifs with h
    · rw [map_mul, map_zpow, lift_a, lift_b]
      simp only [h, ↓reduceIte]
      group
    · rw [lift_a]
      simp [h]
  · simp [handleTransvectionHom]
  · exact i.elim0

/-- **Dehn/handle transvection automorphism of `Orientable g 0`**: sends `a₀ ↦ b₀ ^ m * a₀` and
fixes all other standard generators. -/
def handleTransvectionAut (g : ℕ) (hg : 0 < g) (m : ℤ) : MulAut (Orientable g 0) :=
  MonoidHom.toMulEquiv (handleTransvectionHom g hg m) (handleTransvectionHom g hg (-m))
    (by simpa [neg_neg] using handleTransvectionHom_comp_neg g hg (-m))
    (handleTransvectionHom_comp_neg g hg m)

@[simp]
theorem handleTransvectionAut_a_self (g : ℕ) (hg : 0 < g) (m : ℤ) :
    handleTransvectionAut g hg m (a g 0 ⟨0, hg⟩) = (b g 0 ⟨0, hg⟩) ^ m * a g 0 ⟨0, hg⟩ := by
  simp [handleTransvectionAut, handleTransvectionHom]

@[simp]
theorem handleTransvectionAut_a_ne {g : ℕ} {hg : 0 < g} (m : ℤ) {i : Fin g} (hi : i ≠ ⟨0, hg⟩) :
    handleTransvectionAut g hg m (a g 0 i) = a g 0 i := by
  simp [handleTransvectionAut, handleTransvectionHom, hi]

@[simp]
theorem handleTransvectionAut_b (g : ℕ) (hg : 0 < g) (m : ℤ) (i : Fin g) :
    handleTransvectionAut g hg m (b g 0 i) = b g 0 i := by
  simp [handleTransvectionAut, handleTransvectionHom]

end SurfaceGroup.Orientable

open SurfaceGroup

/-- **Non-characteristic quotients do not preserve finite conjugacy orbits (§3.1 Check 2).** Over a
field of characteristic zero with `0 < g`, let `L` be the invariant line spanned by
`(Pi.single (.inl 0) 1, 0)` inside `abelianizationUnipotent k (orientableAbelianizationHom g k)`.
Even though `abelianizationUnipotent k (orientableAbelianizationHom g k)` has a singleton conjugacy
orbit under `Orientable.pureMappingClassAut g 0`, its quotient `L.quotient` does not: the handle
transvections `a₀ ↦ b₀ ^ m * a₀` produce infinitely many distinct kernels. -/
theorem not_hasFiniteConjugacyOrbitUnder_quotient_abelianizationUnipotent
    {g : ℕ} (hg : 0 < g) (k : Type*) [Field k] [CharZero k] :
    let a := orientableAbelianizationHom g k
    let ρ := Representation.abelianizationUnipotent k a
    let L : Subrepresentation ρ :=
      Subrepresentation.spanSingleton (Pi.single (.inl ⟨0, hg⟩) (1 : k), (0 : k))
        fun _ ↦ ⟨1, Prod.ext (by simp [ρ]) (by simp [ρ])⟩
    ¬HasFiniteConjugacyOrbitUnder (Orientable.pureMappingClassAut g 0) L.quotient.asGroupHom := by
  dsimp only
  set i₀ : Fin g := ⟨0, hg⟩
  set a := orientableAbelianizationHom g k
  set ρ := Representation.abelianizationUnipotent k a
  let v₀ : (Fin g ⊕ Fin g → k) × k := (Pi.single (.inl i₀) 1, 0)
  let L : Subrepresentation ρ :=
    Subrepresentation.spanSingleton v₀ fun _ ↦ ⟨1, Prod.ext (by simp [ρ, v₀]) (by simp [ρ, v₀])⟩
  intro hfin
  have hkerfin := hfin.finite_range_ker_comp
  let w : ℤ → Orientable g 0 := fun n ↦ (Orientable.b g 0 i₀) ^ (-n) * Orientable.a g 0 i₀
  have hmem_ker_iff (m n : ℤ) :
      w n ∈ (L.quotient.asGroupHom.comp
        (Orientable.handleTransvectionAut g hg m).toMonoidHom).ker ↔ m = n := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hq : L.quotient.asGroupHom (Orientable.handleTransvectionAut g hg m (w n)) = 1 ↔
        ∃ c : k, c • Pi.single (.inl i₀) (1 : k) =
          (a (Orientable.handleTransvectionAut g hg m (w n))).toAdd := by
      constructor
      · intro h1
        have h01 := congrArg
          (fun u : (Module.End k (((Fin g ⊕ Fin g → k) × k) ⧸ L.toSubmodule))ˣ ↦
            u.val (L.toSubmodule.mkQ (0, 1))) h1
        change L.toSubmodule.mkQ (ρ (Orientable.handleTransvectionAut g hg m (w n)) (0, 1)) =
          L.toSubmodule.mkQ (0, 1) at h01
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Subrepresentation.toSubmodule_spanSingleton, Submodule.mem_span_singleton] at h01
        obtain ⟨c, hc⟩ := h01
        refine ⟨c, ?_⟩
        simpa [ρ, v₀] using congrArg Prod.fst hc
      · rintro ⟨c, hc⟩
        apply Units.ext
        apply LinearMap.ext
        intro q
        obtain ⟨⟨v, t⟩, rfl⟩ := L.toSubmodule.mkQ_surjective q
        change L.toSubmodule.mkQ (ρ (Orientable.handleTransvectionAut g hg m (w n)) (v, t)) =
          L.toSubmodule.mkQ (v, t)
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Subrepresentation.toSubmodule_spanSingleton, Submodule.mem_span_singleton]
        refine ⟨t * c, Prod.ext ?_ (by simp [ρ, v₀])⟩
        simpa [ρ, v₀, smul_smul] using congrArg (fun u ↦ t • u) hc
    rw [hq]
    have ha_val :
        (a (Orientable.handleTransvectionAut g hg m (w n))).toAdd =
          ((m - n : ℤ) : k) • Pi.single (.inr i₀) (1 : k) + Pi.single (.inl i₀) (1 : k) := by
      simp only [w, i₀, map_mul, map_zpow, Orientable.handleTransvectionAut_b,
        Orientable.handleTransvectionAut_a_self]
      simp only [a, orientableAbelianizationHom_b,
        orientableAbelianizationHom_a, toAdd_mul, toAdd_zpow, toAdd_ofAdd]
      rw [← add_assoc, ← add_zsmul, add_comm (-n) m, ← sub_eq_add_neg,
        ← Int.cast_smul_eq_zsmul k]
    rw [ha_val]
    constructor
    · rintro ⟨c, hc⟩
      have hcoord := congrArg (fun f : Fin g ⊕ Fin g → k ↦ f (.inr i₀)) hc
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul] at hcoord
      simpa [sub_eq_zero] using hcoord.symm
    · rintro rfl
      refine ⟨1, ?_⟩
      simp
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
