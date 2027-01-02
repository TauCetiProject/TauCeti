/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Projective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.DoubleCosetGL
import TauCeti.Topology.Algebra.Algebra.Basic

/-!
# Integral projective right cosets

Over a Dedekind domain `R` with trivial class group and fraction field `K`, the right cosets of
the image of `GLₙ(R)` in `PGLₙ(K)` correspond to families of local integral projective right
cosets that are trivial at almost all finite places. Injectivity uses the local integrality
criterion for projective classes. For surjectivity, lift the finitely many nontrivial local
cosets to general linear matrices and use the finite adelic factorization for `GLₙ`.

For `R = ℤ`, `K = ℚ` and `n = 2`, this is the coset bijection used in Bhargava and Shankar,
*Binary quartic forms having bounded invariants, and the boundedness of the average rank of
elliptic curves*, Ann. of Math. 181 (2015), proof of Proposition 3.6.
-/

public section

open Filter Matrix QuotientGroup
open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Place" => HeightOneSpectrum R
local notation "A" => FiniteAdeleRing R K
local notation "Γ[" ind "]" => MonoidHom.projectiveImage
  (GeneralLinearGroup.map (n := ind) (algebraMap R K))
local notation "U[" ind "," v "]" => MonoidHom.projectiveImage (GeneralLinearGroup.map (n := ind)
  (ValuationSubring.subtype (HeightOneSpectrum.adicCompletionIntegers K v)))

/-- A family of local integral-projective right cosets with finite support. Its trivial
coordinates are the cosets of the identity matrices. -/
abbrev RestrictedIntegralRightCosets (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  RestrictedProduct (fun v : Place ↦ Quotient (rightRel U[ι, v]))
    (fun _ ↦ {Quotient.mk'' 1}) cofinite

variable {R K} [Subsingleton (ClassGroup R)]

/-- The diagonal map from integral-projective right cosets to restricted local
right cosets. -/
private noncomputable def integralRightCosetsToLocal :
    Quotient (rightRel Γ[ι]) → RestrictedIntegralRightCosets R K ι :=
  Quotient.lift (fun (g : PGL(ι, K)) ↦ RestrictedProduct.mk
    (fun v : Place ↦ Quotient.mk'' (map (algebraMap K (v.adicCompletion K)) g)) (by
    obtain ⟨G, rfl⟩ := mk_surjective g
    filter_upwards [eventually_map_proj_mem_range (R := R)
      (GeneralLinearGroup.map (algebraMap K A) G)] with v hv
    rw [AlgHom.toRingHom_eq_coe, ContinuousAlgHom.toAlgHom_toRingHom, map_proj_map_algebraMap] at hv
    obtain ⟨B, hB⟩ := hv
    rw [Set.mem_singleton_iff, Quotient.eq'', rightRel_apply, one_mul, inv_mem_iff, map_mk, ← hB]
    exact (GeneralLinearGroup.map _).mk_mem_projectiveImage _)) (by
      intro g h hgh
      apply RestrictedProduct.ext
      intro v
      simp only [RestrictedProduct.mk_apply]
      rw [Quotient.eq'', rightRel_apply, ← map_inv, ← map_mul]
      exact mem_projectiveImage_algebraMap_iff.mp (rightRel_apply.mp hgh) v)

/-- The diagonal map acts on representatives by applying the field inclusion at each place. -/
private theorem integralRightCosetsToLocal_mk (g : PGL(ι, K)) (v : Place) :
    (integralRightCosetsToLocal (Quotient.mk'' g)) v =
      Quotient.mk'' (map (algebraMap K (v.adicCompletion K)) g) :=
  (rfl)

private theorem integralRightCosetsToLocal_injective :
    Function.Injective (integralRightCosetsToLocal (R := R) (K := K) (ι := ι)) := by
  intro c d h
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective c
  obtain ⟨j, rfl⟩ := Quotient.mk''_surjective d
  rw [Quotient.eq'', rightRel_apply, mem_projectiveImage_algebraMap_iff]
  intro v
  have hv := congrArg (fun c : RestrictedIntegralRightCosets R K ι ↦ c v) h
  simpa only [integralRightCosetsToLocal_mk, Quotient.eq'', rightRel_apply, map_mul, map_inv]
    using hv

private theorem integralRightCosetsToLocal_surjective :
    Function.Surjective (integralRightCosetsToLocal (R := R) (K := K) (ι := ι)) := by
  classical
  intro c
  let S : Set Place := {v | c v ≠ Quotient.mk'' 1}
  have hS : S.Finite := by
    exact eventually_cofinite.mp (c.eventually.mono fun _ h ↦ Set.mem_singleton_iff.mp h)
  have hLift (v : S) : ∃ G : GL ι (v.val.adicCompletion K), Quotient.mk'' (mk G) = c v := by
    obtain ⟨g, hg⟩ := Quotient.mk''_surjective (c v)
    obtain ⟨G, rfl⟩ := mk_surjective g
    exact ⟨G, hg⟩
  choose B hB using hLift
  let x := extendByOneGL hS ((GeneralLinearGroup.piEquiv _).symm B)
  obtain ⟨G, U, h⟩ := exists_map_mul_integralGL_eq x⁻¹
  have hx : x = integralGL K ι U⁻¹ * GeneralLinearGroup.map (algebraMap K A) G⁻¹ := by
    simpa [mul_inv_rev] using (congrArg Inv.inv h).symm
  refine ⟨Quotient.mk'' (mk G⁻¹), ?_⟩
  apply RestrictedProduct.ext
  intro v
  have hproj := congrArg (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)) hx
  simp only [map_mul, ← map_subtype_map_integralProj, map_proj_map_algebraMap] at hproj
  have hc :
      Quotient.mk'' (mk (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x)) =
        c v := by
    by_cases hv : v ∈ S
    · dsimp only [x]
      rw [map_proj_extendByOneGL_of_mem hS _ hv]
      rw [← GeneralLinearGroup.piEquiv_apply_eq_map_eval, MulEquiv.apply_symm_apply]
      exact hB ⟨v, hv⟩
    · simpa [x, map_proj_extendByOneGL_of_notMem hS _ hv] using (not_not.mp hv).symm
  rw [integralRightCosetsToLocal_mk, map_mk, ← hc, hproj, Quotient.eq'', rightRel_apply, map_mul,
    mul_inv_cancel_right]
  exact (GeneralLinearGroup.map _).mk_mem_projectiveImage _

/-- For a Dedekind domain with trivial class group, the diagonal map on integral projective
right cosets over its fraction field is an equivalence with the restricted family of local
right cosets. -/
noncomputable def integralRightCosetsEquiv :
    Quotient (rightRel Γ[ι]) ≃ RestrictedIntegralRightCosets R K ι :=
  Equiv.ofBijective integralRightCosetsToLocal
    ⟨integralRightCosetsToLocal_injective, integralRightCosetsToLocal_surjective⟩

/-- The projective coset equivalence sends a global coset to its local coset at each place. -/
@[simp] theorem integralRightCosetsEquiv_mk (g : PGL(ι, K)) (v : Place) :
    (integralRightCosetsEquiv (Quotient.mk'' g)) v =
      Quotient.mk'' (map (algebraMap K (v.adicCompletion K)) g) :=
  integralRightCosetsToLocal_mk g v

end Matrix.ProjGenLinGroup
