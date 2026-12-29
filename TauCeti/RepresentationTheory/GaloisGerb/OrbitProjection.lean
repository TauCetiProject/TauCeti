/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.Algebra.DirectSum.Supported

/-!
# Projections onto Galois orbits of weights

For a gerb representation and a Galois-stable set of weights, `weightProj` is the
endomorphism retaining exactly those components. The formula `weightProj_hom_hom`
identifies its linear map with `TauCeti.DirectSum.supportedProj`. This projection
commutes with the extension action because the action permutes the weight spaces
and preserves membership in the set. The lemmas `weightProj_apply_of_mem` and
`weightProj_apply_of_notMem` describe its effect on homogeneous vectors.
The equality `weightProj_idem` gives idempotence in the category of gerb representations.
In particular, `orbitProj` isolates the summand for any one orbit.
-/

public section

open CategoryTheory TauCeti MulAction
open TauCeti.DirectSum

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)
    (s : Set X) (hs : ∀ (σ : K ≃ₐ[F] K) x, ρ σ x ∈ s ↔ x ∈ s)

/-- Projection onto the sum of the weight spaces indexed by a Galois-stable set. -/
noncomputable def weightProj (hs : ∀ (σ : K ≃ₐ[F] K) x, ρ σ x ∈ s ↔ x ∈ s) : V ⟶ V := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine ⟨EquivariantModuleCat.homMk (supportedProj V.grading.piece s) ?_, ?_⟩
  · intro a v
    exact (map_supportedProj (ℳ := V.grading.piece) (𝒩 := V.grading.piece)
      (S := s) (T := s) (DistribSMul.toAddMonoidHom V.toEquivariant a)
      (e := ρ (S.rightHom a)) (V.smul_mem a) (hs (S.rightHom a)) v).symm
  · intro i v hv
    -- The constructor `homMk` has no projection lemma for its underlying linear map.
    change supportedProj V.grading.piece s v ∈ V.grading.piece i
    by_cases hi : i ∈ s
    · rwa [supportedProj_of_mem hv hi]
    · rw [supportedProj_of_notMem hv hi]
      exact zero_mem _

/-- The linear map for a Galois-stable set is the supported projection of the grading. -/
@[simp]
theorem weightProj_hom_hom :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.weightProj s hs).hom.hom = supportedProj V.grading.piece s := (rfl)

/-- The projection for a Galois-stable set fixes homogeneous vectors of weights in the set. -/
-- Simplification first rewrites the underlying linear map with `weightProj_hom_hom`.
theorem weightProj_apply_of_mem {i : X} {v : V.toEquivariant} (hv : v ∈ V.grading.piece i)
    (hi : i ∈ s) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.weightProj s hs).hom.hom v = v := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [weightProj_hom_hom, supportedProj_of_mem hv hi]

/-- The projection for a Galois-stable set kills homogeneous vectors of weights outside it. -/
-- Simplification first rewrites the underlying linear map with `weightProj_hom_hom`.
theorem weightProj_apply_of_notMem {i : X} {v : V.toEquivariant} (hv : v ∈ V.grading.piece i)
    (hi : i ∉ s) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.weightProj s hs).hom.hom v = 0 := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [weightProj_hom_hom, supportedProj_of_notMem hv hi]

/-- Projection onto a Galois-stable set of weights is idempotent. -/
@[reassoc (attr := simp)]
theorem weightProj_idem : V.weightProj s hs ≫ V.weightProj s hs = V.weightProj s hs := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  ext v
  simp only [comp_hom, EquivariantModuleCat.comp_hom, LinearMap.comp_apply, weightProj_hom_hom,
    supportedProj_supportedProj, Set.inter_self]

/-- Projection onto the sum of the weight spaces in the Galois orbit of `x`. -/
noncomputable def orbitProj (x : X) : V ⟶ V := by
  letI := MulAction.compHom X ρ
  refine V.weightProj (orbit (K ≃ₐ[F] K) x) ?_
  intro σ y
  -- Read the action of the endomorphism as the induced group action for `orbit_smul`.
  change σ • y ∈ orbit (K ≃ₐ[F] K) x ↔ _
  rw [← orbit_eq_iff, orbit_smul, orbit_eq_iff]

/-- The linear map of the orbit projection retains the components in that orbit. -/
@[simp]
theorem orbitProj_hom_hom (x : X) :
    letI := MulAction.compHom X ρ
    letI := MulSemiringAction.compHom K S.rightHom
    (V.orbitProj x).hom.hom = supportedProj V.grading.piece (orbit (K ≃ₐ[F] K) x) := by
  unfold orbitProj
  exact V.weightProj_hom_hom _ _

/-- Projection onto the Galois orbit of a weight is idempotent. -/
@[reassoc (attr := simp)]
theorem orbitProj_idem (x : X) : V.orbitProj x ≫ V.orbitProj x = V.orbitProj x := by
  unfold orbitProj
  exact V.weightProj_idem _ _

end GroupExtension.GerbRep
