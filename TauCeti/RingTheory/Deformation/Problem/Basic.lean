/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import TauCeti.RingTheory.Deformation.FixedDeterminant.Basic
public import TauCeti.RingTheory.Deformation.Restriction

/-!
# Deformation problems

Let `ρbar : G →* GL n k` be a residual representation. A *deformation problem* for `ρbar` is a
condition on its lifts that is compatible with change of coefficients and with strict
conjugation; once the framed lifting functor is represented by a ring, deformation problems
correspond to its ideals stable under strict conjugation (Clozel–Harris–Taylor, Lemma 2.2.3). On
the Artinian coefficient category `C_Λ` a deformation problem is a family `D(A)` of lifts of `ρbar`
to the objects `A` of `C_Λ` satisfying the following axioms (Clozel–Harris–Taylor,
Definition 2.2.2; Gee, Definition 3.16):

* `D(k)` contains the residual representation;
* `D` is a subfunctor of the framed lifting functor: it is preserved by pushforward along every
  morphism of `C_Λ`;
* `D` descends along injective morphisms: if `f : A ⟶ B` is injective and the pushforward of `ρ`
  along `f` lies in `D(B)`, then `ρ` lies in `D(A)`;
* `D` glues: for `f : A' ⟶ A` and a surjective `g : A'' ⟶ A`, a lift to the fibre product
  `A' ×_A A''` lies in `D` as soon as its two projections do;
* `D(A)` is stable under conjugation by the strict kernel `Γ̂ₙ(A)`.

Over complete Noetherian coefficients one also asks that membership be detected along a
decreasing separated filtration of ideals. On `C_Λ` this follows from the other axioms: an
intersection of ideals of an Artinian ring is already a finite intersection, and the
gluing and descent axioms detect membership along finitely many quotients
(`TauCeti.Deformation.DeformationProblem.mem_iff_forall_map_mem`). Precisely, for any family of
morphisms `fᵢ : A ⟶ Bᵢ` of `C_Λ` whose kernels have zero intersection, a lift lies in `D(A)`
exactly when all its pushforwards lie in `D(Bᵢ)`; no single `fᵢ` needs to be injective.

Deformation problems are closed under arbitrary intersections, so they form a complete lattice
whose top element is the unrestricted problem of all lifts. Stability under strict conjugation
makes membership a property of strict classes, so a deformation problem also cuts out a subfunctor
of the deformation functor. The lifts with a fixed determinant `χ` form a deformation problem when
`χ` reduces to the determinant of `ρbar`, and the intersection with it is the fixed-determinant
version of any deformation problem.

The local conditions of a global deformation problem are deformation problems for the
restrictions of a global residual representation to decomposition groups. Pulling such a local
problem back along restriction gives a deformation problem for the global residual representation.

## Main definitions

* `TauCeti.Deformation.DeformationProblem Λ ρbar`: the deformation problems for `ρbar`, as
  subfunctors of the framed lifting functor satisfying the axioms above. They form a complete
  lattice, whose top element `⊤` is the unrestricted problem.
* `TauCeti.Deformation.DeformationProblem.strictClassSubfunctor D`: the subfunctor of the
  deformation functor of strict classes of lifts in `D`.
* `TauCeti.Deformation.DeformationProblem.fixedDet χ hχ`: the lifts with determinant `χ`.
* `TauCeti.Deformation.DeformationProblem.comap ι D`: for `ι : H →ₜ* G` and a deformation problem
  `D` for `ρbar ∘ ι`, the lifts of `ρbar` whose restriction along `ι` satisfies `D`.

## Main results

* `TauCeti.Deformation.DeformationProblem.mem_pullback_iff`: a lift to a fibre product lies in `D`
  exactly when both its projections do.
* `TauCeti.Deformation.DeformationProblem.mem_iff_forall_map_mem`: membership in `D` is detected
  by any family of morphisms whose kernels have zero intersection.
* `TauCeti.Deformation.DeformationProblem.mem_iff_forall_map_toQuotient_mem`: in particular it is
  detected by the quotients by a family of proper ideals with zero intersection, such as a
  separated filtration.
* `TauCeti.Deformation.DeformationProblem.mk_mem_strictClassSubfunctor_obj_iff`: a strict class
  lies in `D` exactly when one, equivalently every, representative does.
* `TauCeti.Deformation.DeformationProblem.mem_comap_strictClassSubfunctor_obj_iff`: a strict class
  satisfies the pullback of `D` exactly when its restriction satisfies `D`.
* `TauCeti.Deformation.DeformationProblem.comap_fixedDet`: along a surjection, the pullback of the
  fixed-determinant problem for `χ ∘ ι` is the one for `χ`.

## References

* L. Clozel, M. Harris and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), §2.2, Definition 2.2.2 and Lemma 2.2.3.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3, Definition 3.16.
-/

public section

open CategoryTheory IsLocalRing Matrix

universe u v w x

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]

variable (Λ) in
/-- A *deformation problem* for the residual representation `ρbar`: a subfunctor `D` of the framed
lifting functor on `C_Λ` that contains the residual representation, descends along injective
morphisms, glues along fibre products and is stable under strict conjugation (Clozel–Harris–Taylor,
Definition 2.2.2). -/
structure DeformationProblem (ρbar : G →* GL n k) extends Subfunctor (liftFunctor Λ ρbar) where
  /-- The residual representation, the only lift to `k`, satisfies the problem. -/
  residue_mem' (ρ : Lift ρbar (residue Λ k)) : ρ ∈ obj (residue Λ k)
  /-- Membership descends along injective morphisms. -/
  mem_of_map_mem' {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (hf : Function.Injective f.hom.left.hom)
    {ρ : Lift ρbar A} : Lift.map f ρ ∈ obj B → ρ ∈ obj A
  /-- A lift to a fibre product satisfies the problem when both its projections do. -/
  mem_pullback' {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) {ρ : Lift ρbar (pullback f g hg)} :
    Lift.map (pullbackFst f g hg) ρ ∈ obj A' → Lift.map (pullbackSnd f g hg) ρ ∈ obj A'' →
      ρ ∈ obj (pullback f g hg)
  /-- The problem is stable under conjugation by the strict kernel. -/
  smul_mem' {A : ArtinLocalAlg Λ k} (a : A.strictKernel n) {ρ : Lift ρbar A} :
    ρ ∈ obj A → a • ρ ∈ obj A

namespace DeformationProblem

variable {ρbar : G →* GL n k} (D : DeformationProblem Λ ρbar) {A B C : ArtinLocalAlg Λ k}

/-- A deformation problem is determined by its underlying subfunctor. -/
theorem toSubfunctor_injective :
    Function.Injective (toSubfunctor : DeformationProblem Λ ρbar → _) := by
  rintro ⟨⟩ ⟨⟩ h
  congr

/-- Deformation problems with the same lifts are equal. -/
@[ext]
theorem ext {D D' : DeformationProblem Λ ρbar}
    (h : ∀ (A : ArtinLocalAlg Λ k) (ρ : Lift ρbar A), ρ ∈ D.obj A ↔ ρ ∈ D'.obj A) : D = D' :=
  toSubfunctor_injective (Subfunctor.ext (funext fun A ↦ Set.ext (h A)))

/-- The residual representation, the only lift to `k`, satisfies every deformation problem. -/
theorem residue_mem (ρ : Lift ρbar (residue Λ k)) : ρ ∈ D.obj (residue Λ k) :=
  D.residue_mem' ρ

/-- A deformation problem is preserved by pushforward along morphisms of `C_Λ`. -/
theorem map_mem (f : A ⟶ B) {ρ : Lift ρbar A} (hρ : ρ ∈ D.obj A) : Lift.map f ρ ∈ D.obj B :=
  D.toSubfunctor.map f hρ

/-- Membership in a deformation problem descends along injective morphisms. -/
theorem mem_of_map_mem (f : A ⟶ B) (hf : Function.Injective f.hom.left.hom) {ρ : Lift ρbar A}
    (hρ : Lift.map f ρ ∈ D.obj B) : ρ ∈ D.obj A :=
  D.mem_of_map_mem' f hf hρ

/-- Along an injective morphism, a lift satisfies a deformation problem exactly when its
pushforward does. -/
theorem map_mem_iff (f : A ⟶ B) (hf : Function.Injective f.hom.left.hom) {ρ : Lift ρbar A} :
    Lift.map f ρ ∈ D.obj B ↔ ρ ∈ D.obj A :=
  ⟨D.mem_of_map_mem f hf, D.map_mem f⟩

/-- A lift to a fibre product satisfies a deformation problem exactly when both its projections
do. -/
theorem mem_pullback_iff {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) {ρ : Lift ρbar (pullback f g hg)} :
    ρ ∈ D.obj (pullback f g hg) ↔
      Lift.map (pullbackFst f g hg) ρ ∈ D.obj A' ∧ Lift.map (pullbackSnd f g hg) ρ ∈ D.obj A'' :=
  ⟨fun hρ ↦ ⟨D.map_mem _ hρ, D.map_mem _ hρ⟩, fun h ↦ D.mem_pullback' f g hg h.1 h.2⟩

/-- A deformation problem is stable under conjugation by the strict kernel. -/
@[simp]
theorem smul_mem_iff (a : A.strictKernel n) {ρ : Lift ρbar A} : a • ρ ∈ D.obj A ↔ ρ ∈ D.obj A :=
  ⟨fun h ↦ by simpa using D.smul_mem' a⁻¹ h, D.smul_mem' a⟩

/-! ### The lattice of deformation problems -/

/-- Deformation problems are ordered by inclusion. -/
instance : PartialOrder (DeformationProblem Λ ρbar) :=
  PartialOrder.lift _ toSubfunctor_injective

/-- One deformation problem is finer than another when each of its lifts satisfies the other. -/
theorem le_iff {D D' : DeformationProblem Λ ρbar} :
    D ≤ D' ↔ ∀ (A : ArtinLocalAlg Λ k) (ρ : Lift ρbar A), ρ ∈ D.obj A → ρ ∈ D'.obj A :=
  Iff.rfl

/-- The intersection of a set of deformation problems. -/
instance : InfSet (DeformationProblem Λ ρbar) where
  sInf S :=
    { obj A := {ρ | ∀ D ∈ S, ρ ∈ D.obj A}
      map f _ hρ D hD := D.map_mem f (hρ D hD)
      residue_mem' ρ D _ := D.residue_mem ρ
      mem_of_map_mem' f hf _ hρ D hD := D.mem_of_map_mem f hf (hρ D hD)
      mem_pullback' f g hg _ h₁ h₂ D hD := D.mem_pullback' f g hg (h₁ D hD) (h₂ D hD)
      smul_mem' a _ hρ D hD := D.smul_mem' a (hρ D hD) }

/-- A lift satisfies the intersection of a set of deformation problems exactly when it satisfies
each of them. -/
@[simp]
theorem mem_sInf_obj {S : Set (DeformationProblem Λ ρbar)} {ρ : Lift ρbar A} :
    ρ ∈ (sInf S).obj A ↔ ∀ D ∈ S, ρ ∈ D.obj A :=
  Iff.rfl

/-- A lift satisfies the intersection of a family of deformation problems exactly when it
satisfies each of them. -/
@[simp]
theorem mem_iInf_obj {ι : Sort*} {D : ι → DeformationProblem Λ ρbar} {ρ : Lift ρbar A} :
    ρ ∈ (⨅ i, D i).obj A ↔ ∀ i, ρ ∈ (D i).obj A :=
  mem_sInf_obj.trans Set.forall_mem_range

/-- The intersection of two deformation problems. -/
instance : Min (DeformationProblem Λ ρbar) where
  min D D' :=
    { obj A := D.obj A ∩ D'.obj A
      map f _ hρ := ⟨D.map_mem f hρ.1, D'.map_mem f hρ.2⟩
      residue_mem' ρ := ⟨D.residue_mem ρ, D'.residue_mem ρ⟩
      mem_of_map_mem' f hf _ hρ := ⟨D.mem_of_map_mem f hf hρ.1, D'.mem_of_map_mem f hf hρ.2⟩
      mem_pullback' f g hg _ h₁ h₂ := ⟨D.mem_pullback' f g hg h₁.1 h₂.1,
        D'.mem_pullback' f g hg h₁.2 h₂.2⟩
      smul_mem' a _ hρ := ⟨D.smul_mem' a hρ.1, D'.smul_mem' a hρ.2⟩ }

/-- A lift satisfies the intersection of two deformation problems exactly when it satisfies
both. -/
@[simp]
theorem mem_inf_obj {D D' : DeformationProblem Λ ρbar} {ρ : Lift ρbar A} :
    ρ ∈ (D ⊓ D').obj A ↔ ρ ∈ D.obj A ∧ ρ ∈ D'.obj A :=
  Iff.rfl

/-- The *unrestricted* deformation problem, consisting of all lifts. -/
instance : Top (DeformationProblem Λ ρbar) where
  top :=
    { toSubfunctor := ⊤
      residue_mem' _ := Set.mem_univ _
      mem_of_map_mem' _ _ _ _ := Set.mem_univ _
      mem_pullback' _ _ _ _ _ _ := Set.mem_univ _
      smul_mem' _ _ _ := Set.mem_univ _ }

/-- Every lift satisfies the unrestricted deformation problem. -/
@[simp]
theorem mem_top_obj (ρ : Lift ρbar A) : ρ ∈ (⊤ : DeformationProblem Λ ρbar).obj A :=
  Set.mem_univ ρ

/-- The unrestricted deformation problem is the whole framed lifting functor. -/
theorem toSubfunctor_top : (⊤ : DeformationProblem Λ ρbar).toSubfunctor = ⊤ :=
  (rfl)

/-- Deformation problems form a complete lattice, ordered by inclusion, with infima given by
intersection and top element the unrestricted problem. -/
instance : CompleteLattice (DeformationProblem Λ ρbar) where
  __ := completeLatticeOfInf (DeformationProblem Λ ρbar) fun _ ↦
    ⟨fun D hD ↦ le_iff.mpr fun _ _ hρ ↦ mem_sInf_obj.mp hρ D hD,
      fun _ hD ↦ le_iff.mpr fun _ _ hρ ↦ mem_sInf_obj.mpr fun _ hD' ↦ le_iff.mp (hD hD') _ _ hρ⟩
  inf := min
  inf_le_left _ _ := le_iff.mpr fun _ _ hρ ↦ hρ.1
  inf_le_right _ _ := le_iff.mpr fun _ _ hρ ↦ hρ.2
  le_inf _ _ _ h₁ h₂ := le_iff.mpr fun _ _ hρ ↦ ⟨le_iff.mp h₁ _ _ hρ, le_iff.mp h₂ _ _ hρ⟩
  top := ⊤
  le_top _ := le_iff.mpr fun _ ρ _ ↦ mem_top_obj ρ

/-! ### Detecting membership along families of morphisms -/

/-- If the kernel of `f : A ⟶ B` is contained in that of `g : A ⟶ C` and the pushforward of `ρ`
along `f` satisfies `D`, then so does its pushforward along `g`. -/
theorem map_mem_of_ker_le (f : A ⟶ B) (g : A ⟶ C)
    (h : RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left) ≤
      RingHom.ker (g.hom.left.hom : A.obj.left →+* C.obj.left)) {ρ : Lift ρbar A}
    (hρ : Lift.map f ρ ∈ D.obj B) : Lift.map g ρ ∈ D.obj C := by
  have hI : RingHom.ker (f.hom.left.hom : A.obj.left →+* B.obj.left) ≠ ⊤ :=
    RingHom.ker_ne_top _
  -- `f` factors through `A ⧸ ker f` by an injective morphism, along which `ρ` descends.
  have hq : Lift.map (A.toQuotient _ hI) ρ ∈ D.obj _ := by
    refine D.mem_of_map_mem (quotientLift hI f le_rfl) ?_ ?_
    · exact quotientLift_injective hI le_rfl le_rfl
    · rwa [← Lift.map_comp, toQuotient_comp_quotientLift]
  rw [← toQuotient_comp_quotientLift hI g h, Lift.map_comp]
  exact D.map_mem _ hq

/-- The pushforward of `ρ` along `f : A ⟶ B` satisfies `D` exactly when its pushforward to the
quotient of `A` by the kernel of `f` does. -/
theorem map_mem_iff_map_toQuotient_mem (f : A ⟶ B) {ρ : Lift ρbar A} :
    Lift.map f ρ ∈ D.obj B ↔
      Lift.map
        (A.toQuotient _ (RingHom.ker_ne_top (f.hom.left.hom : A.obj.left →+* B.obj.left))) ρ ∈
        D.obj _ :=
  ⟨D.map_mem_of_ker_le f _ (ker_toQuotient _ _ _).ge,
    D.map_mem_of_ker_le _ f (ker_toQuotient _ _ _).le⟩

/-- If the pushforwards of `ρ` along `f₁` and `f₂` satisfy `D`, then so does its pushforward along
every `g` whose kernel contains `ker f₁ ⊓ ker f₂`. -/
theorem map_mem_of_inf_ker_le {B₁ B₂ : ArtinLocalAlg Λ k} (f₁ : A ⟶ B₁) (f₂ : A ⟶ B₂)
    (g : A ⟶ C)
    (h : RingHom.ker (f₁.hom.left.hom : A.obj.left →+* B₁.obj.left) ⊓
        RingHom.ker (f₂.hom.left.hom : A.obj.left →+* B₂.obj.left) ≤
      RingHom.ker (g.hom.left.hom : A.obj.left →+* C.obj.left))
    {ρ : Lift ρbar A} (h₁ : Lift.map f₁ ρ ∈ D.obj B₁) (h₂ : Lift.map f₂ ρ ∈ D.obj B₂) :
    Lift.map g ρ ∈ D.obj C := by
  -- Glue the quotients by the two kernels over the quotient by their sum.
  set I := RingHom.ker (f₁.hom.left.hom : A.obj.left →+* B₁.obj.left)
  set J := RingHom.ker (f₂.hom.left.hom : A.obj.left →+* B₂.obj.left)
  have hI : I ≠ ⊤ := RingHom.ker_ne_top _
  have hJ : J ≠ ⊤ := RingHom.ker_ne_top _
  have hIJ : I ⊔ J ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (sup_le (le_maximalIdeal hI) (le_maximalIdeal hJ))
  set Q := A.toQuotient (I ⊔ J) hIJ
  let q₁ := quotientLift hI Q (by rw [ker_toQuotient]; exact le_sup_left)
  let q₂ := quotientLift hJ Q (by rw [ker_toQuotient]; exact le_sup_right)
  have hq₂ : Function.Surjective q₂.hom.left.hom :=
    quotientLift_surjective hJ _ (toQuotient_surjective _ _ _)
  have hsq := isPullback q₁ q₂ hq₂
  -- The morphism `φ : A ⟶ A ⧸ I ×_{A ⧸ (I ⊔ J)} A ⧸ J` has kernel `I ⊓ J`.
  let φ := hsq.lift (A.toQuotient I hI) (A.toQuotient J hJ)
    (by rw [toQuotient_comp_quotientLift, toQuotient_comp_quotientLift])
  have hφ₁ : φ ≫ pullbackFst q₁ q₂ hq₂ = A.toQuotient I hI := hsq.lift_fst _ _ _
  have hφ₂ : φ ≫ pullbackSnd q₁ q₂ hq₂ = A.toQuotient J hJ := hsq.lift_snd _ _ _
  have hker : RingHom.ker (φ.hom.left.hom : A.obj.left →+* (pullback q₁ q₂ hq₂).obj.left) ≤
      I ⊓ J :=
    le_inf ((ker_le_ker_comp φ _).trans_eq (by rw [hφ₁, ker_toQuotient]))
      ((ker_le_ker_comp φ _).trans_eq (by rw [hφ₂, ker_toQuotient]))
  have hφ : Lift.map φ ρ ∈ D.obj _ := by
    refine D.mem_pullback' q₁ q₂ hq₂ ?_ ?_
    · rw [← Lift.map_comp, hφ₁]
      exact (D.map_mem_iff_map_toQuotient_mem f₁).mp h₁
    · rw [← Lift.map_comp, hφ₂]
      exact (D.map_mem_iff_map_toQuotient_mem f₂).mp h₂
  exact D.map_mem_of_ker_le φ g (hker.trans h) hφ

/-- If the pushforwards of `ρ` along finitely many morphisms `f i`, `i ∈ s`, satisfy `D`, then so
does its pushforward along every `g` whose kernel contains the intersection of their kernels. -/
theorem map_mem_of_biInf_ker_le {ι : Type*} {B : ι → ArtinLocalAlg Λ k} (f : ∀ i, A ⟶ B i)
    (s : Finset ι) (g : A ⟶ C)
    (h : ⨅ i ∈ s, RingHom.ker ((f i).hom.left.hom : A.obj.left →+* (B i).obj.left) ≤
      RingHom.ker (g.hom.left.hom : A.obj.left →+* C.obj.left))
    {ρ : Lift ρbar A} (hρ : ∀ i ∈ s, Lift.map (f i) ρ ∈ D.obj (B i)) :
    Lift.map g ρ ∈ D.obj C := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    simp only [Finset.notMem_empty, iInf_of_empty, iInf_top, top_le_iff] at h
    exact absurd h (RingHom.ker_ne_top _)
  | insert i s _ ih =>
    rw [Finset.iInf_insert] at h
    by_cases hJ : ⨅ j ∈ s, RingHom.ker ((f j).hom.left.hom : A.obj.left →+* (B j).obj.left) = ⊤
    · rw [hJ, inf_top_eq] at h
      exact D.map_mem_of_ker_le (f i) g h (hρ i (Finset.mem_insert_self i s))
    · refine D.map_mem_of_inf_ker_le (f i) (A.toQuotient _ hJ) g
        (by rwa [ker_toQuotient]) (hρ i (Finset.mem_insert_self i s)) ?_
      exact ih _ (ker_toQuotient _ _ _).ge fun j hj ↦ hρ j (Finset.mem_insert_of_mem hj)

/-- If the pushforwards of `ρ` along a family of morphisms `f i` satisfy `D`, then so does its
pushforward along every `g` whose kernel contains the intersection of their kernels. -/
theorem map_mem_of_iInf_ker_le {ι : Type*} {B : ι → ArtinLocalAlg Λ k} (f : ∀ i, A ⟶ B i)
    (g : A ⟶ C) (h : ⨅ i, RingHom.ker ((f i).hom.left.hom : A.obj.left →+* (B i).obj.left) ≤
      RingHom.ker (g.hom.left.hom : A.obj.left →+* C.obj.left))
    {ρ : Lift ρbar A} (hρ : ∀ i, Lift.map (f i) ρ ∈ D.obj (B i)) : Lift.map g ρ ∈ D.obj C := by
  -- An intersection of ideals of the Artinian ring `A` is already a finite intersection.
  have hc : IsCompactElement
      (OrderDual.toDual (RingHom.ker (g.hom.left.hom : A.obj.left →+* C.obj.left))) :=
    isSupFiniteCompact_iff_all_elements_compact.mp WellFoundedGT.isSupFiniteCompact _
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup
    (fun i ↦ OrderDual.toDual (RingHom.ker ((f i).hom.left.hom : A.obj.left →+* (B i).obj.left)))
    h
  exact D.map_mem_of_biInf_ker_le f s g hs fun i _ ↦ hρ i

/-- A lift satisfies a deformation problem exactly when its pushforwards along a family of
morphisms whose kernels have zero intersection all do. None of the morphisms needs to be
injective, and the family need not be finite. -/
theorem mem_iff_forall_map_mem {ι : Type*} {B : ι → ArtinLocalAlg Λ k} (f : ∀ i, A ⟶ B i)
    (hf : ⨅ i, RingHom.ker ((f i).hom.left.hom : A.obj.left →+* (B i).obj.left) = ⊥)
    {ρ : Lift ρbar A} :
    ρ ∈ D.obj A ↔ ∀ i, Lift.map (f i) ρ ∈ D.obj (B i) := by
  refine ⟨fun hρ i ↦ D.map_mem (f i) hρ, fun hρ ↦ ?_⟩
  simpa using D.map_mem_of_iInf_ker_le f (𝟙 A) (hf.trans_le bot_le) hρ

/-- A lift satisfies a deformation problem exactly when its images modulo a family of proper
ideals with zero intersection all do. In particular membership is detected along every decreasing
separated filtration of ideals. -/
theorem mem_iff_forall_map_toQuotient_mem {ι : Type*} (I : ι → Ideal A.obj.left)
    (hI : ∀ i, I i ≠ ⊤) (hI' : ⨅ i, I i = ⊥) {ρ : Lift ρbar A} :
    ρ ∈ D.obj A ↔ ∀ i, Lift.map (A.toQuotient (I i) (hI i)) ρ ∈ D.obj _ :=
  D.mem_iff_forall_map_mem _ (by simpa only [ker_toQuotient] using hI')

/-! ### Strict classes -/

/-- The strict classes of lifts satisfying a deformation problem, as a subfunctor of the
deformation functor: the image of `D` under the quotient map from lifts to strict classes. -/
def strictClassSubfunctor : Subfunctor (strictClassFunctor Λ ρbar) :=
  D.toSubfunctor.image (toStrictClass Λ ρbar)

/-- A strict class satisfies a deformation problem exactly when a representative does; by
stability under strict conjugation every representative then does. -/
@[simp]
theorem mk_mem_strictClassSubfunctor_obj_iff {ρ : Lift ρbar A} :
    StrictClass.mk ρ ∈ D.strictClassSubfunctor.obj A ↔ ρ ∈ D.obj A :=
  StrictClass.mk_mem_image_toStrictClass_obj_iff fun a _ ↦ (D.smul_mem_iff a).mpr

/-- The unrestricted deformation problem cuts out the whole deformation functor. -/
@[simp]
theorem strictClassSubfunctor_top :
    (⊤ : DeformationProblem Λ ρbar).strictClassSubfunctor = ⊤ := by
  refine Subfunctor.ext (funext fun A ↦ Set.eq_univ_of_forall fun c ↦ ?_)
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  exact (mk_mem_strictClassSubfunctor_obj_iff _).mpr (mem_top_obj ρ)

/-- The strict classes satisfying an intersection of two deformation problems are those
satisfying both. -/
@[simp]
theorem strictClassSubfunctor_inf (D' : DeformationProblem Λ ρbar) :
    (D ⊓ D').strictClassSubfunctor = D.strictClassSubfunctor ⊓ D'.strictClassSubfunctor := by
  refine Subfunctor.ext (funext fun A ↦ Set.ext fun c ↦ ?_)
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  rw [Subfunctor.min_obj]
  exact (mk_mem_strictClassSubfunctor_obj_iff _).trans (mem_inf_obj.trans
    (and_congr (mk_mem_strictClassSubfunctor_obj_iff _).symm
      (mk_mem_strictClassSubfunctor_obj_iff _).symm))

/-! ### Fixed determinant -/

/-- The lifts with determinant `χ` form a deformation problem when `χ` reduces to the determinant
of `ρbar`. For a deformation problem `D`, the problem `D ⊓ fixedDet χ hχ` consists of the lifts in
`D` with determinant `χ`. -/
def fixedDet (χ : G →* Λˣ)
    (hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    DeformationProblem Λ ρbar where
  toSubfunctor := fixedDetLiftFunctor Λ ρbar χ
  residue_mem' _ := mem_fixedDetLiftFunctor_obj_iff.mpr (mem_fixedDetLifts_residue_iff.mpr hχ)
  mem_of_map_mem' f hf ρ hρ := by
    simp only [mem_fixedDetLiftFunctor_obj_iff, mem_fixedDetLifts_iff, Lift.map_apply,
      GeneralLinearGroup.map_det] at hρ ⊢
    refine fun g ↦ Units.map_injective hf ((hρ g).trans ?_)
    ext
    simp
  mem_pullback' f g hg ρ h₁ h₂ := by
    simp only [mem_fixedDetLiftFunctor_obj_iff, mem_fixedDetLifts_iff, Lift.map_apply,
      GeneralLinearGroup.map_det, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.coe_coe] at h₁ h₂ ⊢
    exact fun σ ↦ pullback_ext f g hg ((h₁ σ).trans (AlgHom.commutes _ _).symm)
      ((h₂ σ).trans (AlgHom.commutes _ _).symm)
  smul_mem' a _ hρ := mem_fixedDetLiftFunctor_obj_iff.mpr
    ((fixedDetLifts ρbar χ _).smul_mem a (mem_fixedDetLiftFunctor_obj_iff.mp hρ))

/-- The lifts satisfying the fixed-determinant problem are those with determinant `χ`. -/
@[simp]
theorem mem_fixedDet_obj_iff {χ : G →* Λˣ}
    {hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)}
    {ρ : Lift ρbar A} : ρ ∈ (fixedDet χ hχ).obj A ↔ ρ ∈ fixedDetLifts ρbar χ A :=
  mem_fixedDetLiftFunctor_obj_iff

/-- The fixed-determinant problem is the functor of lifts with determinant `χ`. -/
theorem toSubfunctor_fixedDet (χ : G →* Λˣ)
    (hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    (fixedDet χ hχ).toSubfunctor = fixedDetLiftFunctor Λ ρbar χ :=
  (rfl)

/-- The strict classes satisfying the fixed-determinant problem are those with determinant `χ`. -/
@[simp]
theorem strictClassSubfunctor_fixedDet (χ : G →* Λˣ)
    (hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    (fixedDet χ hχ).strictClassSubfunctor = fixedDetStrictClassFunctor Λ ρbar χ := by
  refine Subfunctor.ext (funext fun A ↦ Set.ext fun c ↦ ?_)
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  exact ((mk_mem_strictClassSubfunctor_obj_iff _).trans mem_fixedDet_obj_iff).trans
    StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.symm

/-! ### Pulling back along restriction -/

section Comap

variable {H : Type*} [Monoid H] [TopologicalSpace H]

/-- The *pullback* of a deformation problem `D` for `ρbar ∘ ι` along a continuous homomorphism
`ι : H →ₜ* G`: the lifts of `ρbar` whose restriction along `ι` satisfies `D`. When `ι` is the map
from a decomposition group to a global Galois group, this imposes the local condition `D` on global
lifts. -/
def comap (ι : H →ₜ* G) (D : DeformationProblem Λ (ρbar.comp (ι : H →* G))) :
    DeformationProblem Λ ρbar where
  obj A := {ρ | ρ.restrict ι ∈ D.obj A}
  map f ρ hρ := (congrArg (· ∈ D.obj _) (Lift.restrict_map ι f ρ)).mpr (D.map_mem f hρ)
  residue_mem' ρ := D.residue_mem _
  mem_of_map_mem' f hf ρ hρ := D.mem_of_map_mem f hf (by rwa [← Lift.restrict_map])
  mem_pullback' f g hg ρ h₁ h₂ :=
    D.mem_pullback' f g hg (by rwa [← Lift.restrict_map]) (by rwa [← Lift.restrict_map])
  smul_mem' a ρ hρ := by
    have h := D.smul_mem' a hρ
    rw [← Lift.restrict_smul] at h
    exact h

/-- A lift satisfies the pullback of `D` along `ι` exactly when its restriction along `ι` satisfies
`D`. -/
@[simp]
theorem mem_comap_obj_iff {ι : H →ₜ* G} {D : DeformationProblem Λ (ρbar.comp (ι : H →* G))}
    {ρ : Lift ρbar A} : ρ ∈ (D.comap ι).obj A ↔ ρ.restrict ι ∈ D.obj A :=
  Iff.rfl

/-- Pulling back the unrestricted problem gives the unrestricted problem. -/
@[simp]
theorem comap_top (ι : H →ₜ* G) :
    (⊤ : DeformationProblem Λ (ρbar.comp (ι : H →* G))).comap ι = ⊤ :=
  ext fun _ _ ↦ by simp

/-- Pulling back along `ι` is monotone. -/
theorem comap_mono (ι : H →ₜ* G) {D D' : DeformationProblem Λ (ρbar.comp (ι : H →* G))}
    (h : D ≤ D') : D.comap ι ≤ D'.comap ι :=
  le_iff.mpr fun _ _ hρ ↦ le_iff.mp h _ _ hρ

/-- Pulling back along `ι` commutes with intersections of two problems. -/
@[simp]
theorem comap_inf (ι : H →ₜ* G) (D D' : DeformationProblem Λ (ρbar.comp (ι : H →* G))) :
    (D ⊓ D').comap ι = D.comap ι ⊓ D'.comap ι :=
  ext fun _ _ ↦ by simp

/-- A strict class satisfies the pullback of `D` along `ι` exactly when its restriction along `ι`
satisfies `D`. -/
@[simp]
theorem mem_comap_strictClassSubfunctor_obj_iff {ι : H →ₜ* G}
    {D : DeformationProblem Λ (ρbar.comp (ι : H →* G))} {c : StrictClass ρbar A} :
    c ∈ (D.comap ι).strictClassSubfunctor.obj A ↔ c.restrict ι ∈ D.strictClassSubfunctor.obj A := by
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  simp

/-- Pulling back the fixed-determinant problem for `χ ∘ ι` along a surjective `ι` gives the
fixed-determinant problem for `χ`. -/
theorem comap_fixedDet {ι : H →ₜ* G} (hι : Function.Surjective ι) (χ : G →* Λˣ)
    (hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    (fixedDet (χ.comp (ι : H →* G)) fun x ↦ hχ (ι x)).comap ι = fixedDet χ hχ :=
  ext fun A ρ ↦ by
    simp only [mem_comap_obj_iff, mem_fixedDet_obj_iff, mem_fixedDetLifts_iff, Lift.restrict_apply,
      MonoidHom.comp_apply, MonoidHom.coe_ofClass]
    exact (hι.forall (p := fun g ↦ GeneralLinearGroup.det (ρ g) =
      Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left) (χ g))).symm

end Comap

end DeformationProblem

end TauCeti.Deformation
