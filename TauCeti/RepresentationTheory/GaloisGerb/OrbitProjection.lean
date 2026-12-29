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
The formula `weightProj_comp_weightProj` identifies composition with intersection.
The projection `orbitProj` is the case of one orbit, as stated by `orbitProj_eq_weightProj`.
Both constructions commute with morphisms by `weightProj_naturality` and
`orbitProj_naturality`.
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

/-- Composing the projections for two Galois-stable sets retains their intersection. -/
@[reassoc (attr := simp)]
theorem weightProj_comp_weightProj (t : Set X)
    (ht : ∀ (σ : K ≃ₐ[F] K) x, ρ σ x ∈ t ↔ x ∈ t) :
    V.weightProj s hs ≫ V.weightProj t ht =
      V.weightProj (t ∩ s) (fun σ x ↦ and_congr (ht σ x) (hs σ x)) := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  ext v
  rw [V.weightProj_hom_hom (t ∩ s) (fun σ x ↦ and_congr (ht σ x) (hs σ x))]
  simp only [comp_hom, EquivariantModuleCat.comp_hom, LinearMap.comp_apply, weightProj_hom_hom,
    supportedProj_supportedProj]

/-- Projection onto a Galois-stable set of weights is idempotent. -/
-- The general composition lemma already simplifies this composite and its reassociation.
@[reassoc]
theorem weightProj_idem : V.weightProj s hs ≫ V.weightProj s hs = V.weightProj s hs := by
  simp only [weightProj_comp_weightProj, Set.inter_self]

/-- Morphisms of gerb representations commute with projection onto a Galois-stable set. -/
-- Naturality moves the projection across a morphism without reducing the composite.
@[reassoc]
theorem weightProj_naturality {W : GerbRep S ρ} (f : V ⟶ W) :
    V.weightProj s hs ≫ f = f ≫ W.weightProj s hs := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  ext v
  simp only [comp_hom, EquivariantModuleCat.comp_hom, LinearMap.comp_apply, weightProj_hom_hom]
  exact map_supportedProj (ℳ := V.grading.piece) (𝒩 := W.grading.piece) (S := s) (T := s)
    f.hom.hom (e := id) (fun i _ h ↦ f.mapsTo i h) (fun _ ↦ Iff.rfl) v

omit [DecidableEq X] in
/-- Transporting a weight by the action preserves membership in a fixed Galois orbit. -/
private theorem orbit_stable (x : X) (σ : K ≃ₐ[F] K) (y : X) :
    letI := MulAction.compHom X ρ
    ρ σ y ∈ orbit (K ≃ₐ[F] K) x ↔ y ∈ orbit (K ≃ₐ[F] K) x := by
  let := MulAction.compHom X ρ
  have h : σ • y = ρ σ y :=
    (MulAction.compHom_smul_def ρ σ y).trans (Module.End.smul_def _ _)
  rw [← h, ← orbit_eq_iff, orbit_smul, orbit_eq_iff]

/-- Projection onto the sum of the weight spaces in the Galois orbit of `x`. -/
noncomputable def orbitProj (x : X) : V ⟶ V :=
  letI := MulAction.compHom X ρ
  V.weightProj (orbit (K ≃ₐ[F] K) x) (orbit_stable (ρ := ρ) x)

/-- The orbit projection is the stable-set projection for any proof of orbit stability. -/
-- The stability proof on the right cannot be inferred by simplification.
theorem orbitProj_eq_weightProj (x : X) :
    letI := MulAction.compHom X ρ
    ∀ hs : ∀ (σ : K ≃ₐ[F] K) y, ρ σ y ∈ orbit (K ≃ₐ[F] K) x ↔ y ∈ orbit (K ≃ₐ[F] K) x,
      V.orbitProj x = V.weightProj (orbit (K ≃ₐ[F] K) x) hs := fun _ ↦ (rfl)

/-- The linear map of the orbit projection retains the components in that orbit. -/
@[simp]
theorem orbitProj_hom_hom (x : X) :
    letI := MulAction.compHom X ρ
    letI := MulSemiringAction.compHom K S.rightHom
    (V.orbitProj x).hom.hom = supportedProj V.grading.piece (orbit (K ≃ₐ[F] K) x) := by
  rw [V.orbitProj_eq_weightProj x (orbit_stable (ρ := ρ) x), weightProj_hom_hom]

/-- The orbit projection fixes homogeneous vectors with weight in the orbit. -/
-- Simplification first rewrites the underlying linear map with `orbitProj_hom_hom`.
theorem orbitProj_apply_of_mem (x : X) {i : X} {v : V.toEquivariant}
    (hv : v ∈ V.grading.piece i) :
    letI := MulAction.compHom X ρ
    letI := MulSemiringAction.compHom K S.rightHom
    i ∈ orbit (K ≃ₐ[F] K) x → (V.orbitProj x).hom.hom v = v := by
  intro hi
  rw [V.orbitProj_eq_weightProj x (orbit_stable (ρ := ρ) x),
    weightProj_apply_of_mem _ _ _ hv hi]

/-- The orbit projection kills homogeneous vectors with weight outside the orbit. -/
-- Simplification first rewrites the underlying linear map with `orbitProj_hom_hom`.
theorem orbitProj_apply_of_notMem (x : X) {i : X} {v : V.toEquivariant}
    (hv : v ∈ V.grading.piece i) :
    letI := MulAction.compHom X ρ
    letI := MulSemiringAction.compHom K S.rightHom
    i ∉ orbit (K ≃ₐ[F] K) x → (V.orbitProj x).hom.hom v = 0 := by
  intro hi
  rw [V.orbitProj_eq_weightProj x (orbit_stable (ρ := ρ) x),
    weightProj_apply_of_notMem _ _ _ hv hi]

/-- Projection onto the Galois orbit of a weight is idempotent. -/
@[reassoc (attr := simp)]
theorem orbitProj_idem (x : X) : V.orbitProj x ≫ V.orbitProj x = V.orbitProj x := by
  rw [V.orbitProj_eq_weightProj x (orbit_stable (ρ := ρ) x), weightProj_idem]

/-- Morphisms of gerb representations commute with projection onto any Galois orbit. -/
-- Naturality moves the projection across a morphism without reducing the composite.
@[reassoc]
theorem orbitProj_naturality (x : X) {W : GerbRep S ρ} (f : V ⟶ W) :
    V.orbitProj x ≫ f = f ≫ W.orbitProj x := by
  rw [V.orbitProj_eq_weightProj x (orbit_stable (ρ := ρ) x),
    W.orbitProj_eq_weightProj x (orbit_stable (ρ := ρ) x),
    weightProj_naturality]

end GroupExtension.GerbRep
