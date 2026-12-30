/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.CompleteLocalAlg
public import TauCeti.RingTheory.Deformation.Restriction
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocallyConstant

/-!
# Continuous lifts of a residual representation to complete coefficient rings

Let `G` be a topological monoid (in practice a profinite group), `k` a field and
`ρbar : G →* GL n k` a residual representation. `TauCeti.Deformation.Lift` defines the lifts of
`ρbar` to the objects of the Artinian coefficient category `C_Λ`. Universal lifts do not live
there: a ring representing the lifting functor is complete and Noetherian but in general not
Artinian. For the trivial character of `ℤ_p` with values in a finite field of characteristic `p`,
for instance, it is the power series ring `Λ⟦T⟧` over a complete discrete valuation ring `Λ`, with
universal lift `1 ↦ 1 + T`. This file defines the lifts of `ρbar` to an object `A` of the complete
coefficient category `\hat{C}_Λ`.

A *continuous lift* of `ρbar` to `A` is a homomorphism `ρ : G →* GL n A`, continuous for the
`𝔪_A`-adic topology on `A`, whose reduction along the augmentation `A → k` is `ρbar`. Since an
object of `\hat{C}_Λ` carries no topology, continuity is expressed through the truncations of `A`:
for every `m` the reduction of `ρ` modulo `𝔪_A ^ (m + 1)` is locally constant. This is equivalent
to continuity of every matrix entry of `ρ` for the `𝔪_A`-adic topology
(`TauCeti.Deformation.ContinuousLift.continuous_apply` and
`Matrix.GeneralLinearGroup.forall_continuous_adicTopology_apply_iff`).

Continuous lifts are pushed forward along the morphisms of `\hat{C}_Λ`, which gives the framed
lifting functor on `\hat{C}_Λ`. On the Artinian objects it is the framed lifting functor of
`TauCeti.Deformation.Lift`: for an object `B` of `C_Λ` some power of `𝔪_B` vanishes, so a
continuous lift to `B` is the same as a lift to `B`. In the other direction, reducing a continuous
lift to `A` modulo `𝔪_A ^ (m + 1)` gives a lift to the truncation `A ⧸ 𝔪_A ^ (m + 1)`. These
truncations are compatible with the transition morphisms, and they determine the continuous lift,
because `A` is separated. Conversely, as `A` is complete, every compatible family of lifts to the
truncations glues to a continuous lift: the continuous lifts to `A` are the compatible families.

## Main definitions

* `TauCeti.Deformation.ContinuousLift ρbar A`: the continuous lifts of `ρbar` to an object `A` of
  `\hat{C}_Λ`.
* `TauCeti.Deformation.ContinuousLift.map f`: the pushforward of continuous lifts along a
  morphism `f` of `\hat{C}_Λ`.
* `TauCeti.Deformation.continuousLiftFunctor Λ ρbar`: the framed lifting functor
  `\hat{C}_Λ ⥤ Type`.
* `TauCeti.Deformation.Lift.equivContinuousLift`: lifts to an object of `C_Λ` are the continuous
  lifts to it, and `TauCeti.Deformation.liftFunctorIsoContinuousLiftFunctor Λ ρbar`: the framed
  lifting functor on `C_Λ` is the restriction of the one on `\hat{C}_Λ`.
* `TauCeti.Deformation.ContinuousLift.truncation ρ m`: the reduction of a continuous lift modulo
  `𝔪_A ^ (m + 1)`, a lift to the truncation `A ⧸ 𝔪_A ^ (m + 1)`.
* `TauCeti.Deformation.ContinuousLift.truncationEquiv ρbar A`: continuous lifts to `A` are the
  families of lifts to the truncations of `A` compatible with the transition morphisms.
* `TauCeti.Deformation.ContinuousLift.restrict ι ρ`: the restriction `ρ ∘ ι` of a continuous lift
  along a continuous homomorphism `ι`, and `TauCeti.Deformation.ContinuousLift.restrictEquiv hι h`:
  restriction along a quotient map `ι` is a bijection when every continuous lift of `ρ₀ ∘ ι` is
  trivial on the kernel of `ι`.
* `TauCeti.Deformation.ContinuousLift.conj Q hQ ρ`: the conjugate `Q * ρ * Q⁻¹` of a continuous lift
  by a matrix over `A`, and `TauCeti.Deformation.ContinuousLift.conjEquiv Q hQ`: conjugation by `Q`
  as a bijection from the continuous lifts of `ρbar` to those of its conjugate by the reduction
  of `Q`.

## Main results

* `TauCeti.Deformation.ContinuousLift.isLocallyConstant_map_of_pow_le_ker`: a continuous lift is
  locally constant after any ring homomorphism killing a power of the maximal ideal.
* `TauCeti.Deformation.ContinuousLift.continuous_apply`: the matrix entries of a continuous lift
  are continuous for the `𝔪_A`-adic topology.
* `TauCeti.Deformation.Lift.equivContinuousLift_map`: the identification of lifts with continuous
  lifts over an object of `C_Λ` commutes with pushforward.
* `TauCeti.Deformation.ContinuousLift.map_truncationMap_truncation`: the truncations of a
  continuous lift are compatible with the transition morphisms, and
  `TauCeti.Deformation.ContinuousLift.map_toTruncation`: the truncation at level `m` is the
  pushforward along the quotient morphism `A ⟶ A ⧸ 𝔪_A ^ (m + 1)`.
* `TauCeti.Deformation.ContinuousLift.ext_of_truncation`: a continuous lift is determined by its
  truncations.
* `TauCeti.Deformation.ContinuousLift.map_truncationHom_truncation`: truncation commutes with
  pushforward along morphisms of `\hat{C}_Λ`.
* `TauCeti.Deformation.ContinuousLift.exists_restrict_eq_iff`: a continuous lift of `ρ₀ ∘ ι`, for a
  quotient map `ι`, is a restriction exactly when it is trivial on the kernel of `ι`.
* `TauCeti.Deformation.ContinuousLift.le_ker_of_isProP`: a continuous lift is trivial on every
  pro-`ℓ` subgroup on which the residual representation is trivial, when `ℓ` is nonzero in `k`.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois groups over `ℚ`*, MSRI Publ. 16
  (1989), 385–437, §§1.1–1.2.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1.
* M. Kisin, *Lectures on deformations of Galois representations*, Lecture 1, (1.1)–(1.2).
-/

public section

open CategoryTheory IsLocalRing Matrix
open scoped Topology

universe u v w x

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]

/-- Reducing a matrix over `A` to `k` after pushing it forward along a morphism `f : A ⟶ B` of
`\hat{C}_Λ` is reducing it to `k`. -/
@[simp]
theorem CompleteLocalAlg.map_augmentation_map {A B : CompleteLocalAlg Λ k} (f : A ⟶ B)
    (a : GL n A.obj.left) :
    GeneralLinearGroup.map (B.augmentation : B.obj.left →+* k)
        (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a) =
      GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a :=
  GeneralLinearGroup.ext fun i j ↦ by simp

variable {G : Type w} [Monoid G] [TopologicalSpace G]

/-- A *continuous lift* of the residual representation `ρbar : G →* GL n k` to an object `A` of the
complete coefficient category `\hat{C}_Λ`: a homomorphism `ρ : G →* GL n A` whose reduction along
the augmentation `A → k` is `ρbar` and which is continuous for the `𝔪_A`-adic topology on `A`.
Continuity is stated without a topology on `A`: for every `m`, the reduction of `ρ` modulo
`𝔪_A ^ (m + 1)` is locally constant. -/
structure ContinuousLift (ρbar : G →* GL n k) (A : CompleteLocalAlg Λ k) where
  /-- The underlying homomorphism `G →* GL n A`. -/
  toMonoidHom : G →* GL n A.obj.left
  /-- The lift is continuous for the `𝔪_A`-adic topology: each of its reductions modulo a power of
  the maximal ideal is locally constant. -/
  isLocallyConstant_map_mk' (m : ℕ) : IsLocallyConstant fun g ↦
    GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) (toMonoidHom g)
  /-- The lift reduces to `ρbar`. -/
  map_augmentation_comp' :
    (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)).comp toMonoidHom = ρbar

namespace ContinuousLift

variable {ρbar : G →* GL n k} {A B C : CompleteLocalAlg Λ k}

instance : FunLike (ContinuousLift ρbar A) G (GL n A.obj.left) where
  coe ρ := ρ.toMonoidHom
  coe_injective ρ ρ' h := by
    cases ρ
    cases ρ'
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (ContinuousLift ρbar A) G (GL n A.obj.left) where
  map_mul ρ := ρ.toMonoidHom.map_mul
  map_one ρ := ρ.toMonoidHom.map_one

/-- Continuous lifts are determined by their values. -/
@[ext]
theorem ext {ρ ρ' : ContinuousLift ρbar A} (h : ∀ g, ρ g = ρ' g) : ρ = ρ' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toMonoidHom (ρ : ContinuousLift ρbar A) : ⇑ρ.toMonoidHom = ρ :=
  (rfl)

@[simp]
theorem coe_mk (ρ : G →* GL n A.obj.left) (h₁ h₂) : ⇑(⟨ρ, h₁, h₂⟩ : ContinuousLift ρbar A) = ρ :=
  (rfl)

/-- The reduction of a continuous lift modulo `𝔪_A ^ (m + 1)` is locally constant. -/
theorem isLocallyConstant_map_mk (ρ : ContinuousLift ρbar A) (m : ℕ) :
    IsLocallyConstant fun g ↦
      GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) (ρ g) :=
  ρ.isLocallyConstant_map_mk' m

/-- A continuous lift becomes locally constant after any ring homomorphism that kills a power of
the maximal ideal. -/
theorem isLocallyConstant_map_of_pow_le_ker (ρ : ContinuousLift ρbar A) {S : Type*} [CommRing S]
    (φ : A.obj.left →+* S) {m : ℕ} (h : maximalIdeal A.obj.left ^ (m + 1) ≤ RingHom.ker φ) :
    IsLocallyConstant fun g ↦ GeneralLinearGroup.map φ (ρ g) := by
  have hφ : GeneralLinearGroup.map (n := n) φ =
      (GeneralLinearGroup.map (Ideal.Quotient.lift _ φ fun a ha ↦ RingHom.mem_ker.mp (h ha))).comp
        (GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)))) := by
    rw [← GeneralLinearGroup.map_comp, Ideal.Quotient.lift_comp_mk]
  simp only [hφ, MonoidHom.comp_apply]
  exact (ρ.isLocallyConstant_map_mk m).comp _

/-- The matrix entries of a continuous lift are continuous for the `𝔪_A`-adic topology. -/
theorem continuous_apply (ρ : ContinuousLift ρbar A) (i j : n) :
    Continuous[_, (maximalIdeal A.obj.left).adicTopology] fun g ↦ ρ g i j :=
  (GeneralLinearGroup.forall_continuous_adicTopology_apply_iff _).mpr ρ.isLocallyConstant_map_mk i j

/-- A continuous lift reduces to the residual representation. -/
@[simp]
theorem map_augmentation_apply (ρ : ContinuousLift ρbar A) (g : G) :
    GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) (ρ g) = ρbar g :=
  DFunLike.congr_fun ρ.map_augmentation_comp' g

/-- The powers of `ρ g - 1` reduce to those of `ρbar g - 1`. -/
theorem map_augmentation_coe_sub_one_pow (ρ : ContinuousLift ρbar A) (g : G) (m : ℕ) :
    (((ρ g : Matrix n n A.obj.left) - 1) ^ m).map (A.augmentation : A.obj.left →+* k) =
      ((ρbar g : Matrix n n k) - 1) ^ m := by
  rw [← RingHom.mapMatrix_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply,
    ← GeneralLinearGroup.val_map_apply, ρ.map_augmentation_apply]

/-- A residual representation admitting a continuous lift is continuous for the discrete topology
on `k`. -/
theorem isLocallyConstant_residual (ρ : ContinuousLift ρbar A) : IsLocallyConstant ρbar := by
  have h : maximalIdeal A.obj.left ^ (0 + 1) ≤ RingHom.ker (A.augmentation : A.obj.left →+* k) :=
    fun a ha ↦ A.augmentation_eq_zero_of_mem_maximalIdeal_pow 0 ha
  simpa only [map_augmentation_apply] using ρ.isLocallyConstant_map_of_pow_le_ker _ h

section Map

/-- The pushforward `g ↦ GL n f (ρ g)` of a continuous lift `ρ` along a morphism `f : A ⟶ B` of
`\hat{C}_Λ`. -/
def map (f : A ⟶ B) (ρ : ContinuousLift ρbar A) : ContinuousLift ρbar B where
  toMonoidHom :=
    (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).comp ρ.toMonoidHom
  isLocallyConstant_map_mk' m := by
    -- Morphisms of `\hat{C}_Λ` are local, so they preserve the powers of the maximal ideals.
    have h : maximalIdeal A.obj.left ^ (m + 1) ≤ RingHom.ker
        ((Ideal.Quotient.mk (maximalIdeal B.obj.left ^ (m + 1))).comp
          (f.hom.left.hom : A.obj.left →+* B.obj.left)) := fun _ ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (CompleteLocalAlg.map_mem_maximalIdeal_pow f le_rfl ha)
    simpa only [GeneralLinearGroup.map_comp, MonoidHom.comp_apply, coe_toMonoidHom] using
      ρ.isLocallyConstant_map_of_pow_le_ker _ h
  map_augmentation_comp' := MonoidHom.ext fun g ↦ by simp

@[simp]
theorem map_apply (f : A ⟶ B) (ρ : ContinuousLift ρbar A) (g : G) :
    map f ρ g = GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) (ρ g) :=
  (rfl)

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem map_id (ρ : ContinuousLift ρbar A) : map (𝟙 A) ρ = ρ :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by simp

/-- Pushforward along a composite is the composite of the pushforwards. -/
theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (ρ : ContinuousLift ρbar A) :
    map (f ≫ f') ρ = map f' (map f ρ) :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by simp

end Map

section Restrict

variable {H : Type*} [Monoid H] [TopologicalSpace H]

/-- The restriction `h ↦ ρ (ι h)` of a continuous lift `ρ` of `ρbar` along a continuous
homomorphism `ι : H →ₜ* G`, a continuous lift of `ρbar ∘ ι`. -/
def restrict (ι : H →ₜ* G) (ρ : ContinuousLift ρbar A) :
    ContinuousLift (ρbar.comp (ι : H →* G)) A where
  toMonoidHom := ρ.toMonoidHom.comp (ι : H →* G)
  isLocallyConstant_map_mk' m := (ρ.isLocallyConstant_map_mk m).comp_continuous (map_continuous ι)
  map_augmentation_comp' := MonoidHom.ext fun h ↦ by simp

/-- The restriction of `ρ` along `ι` takes the value `ρ (ι h)` at `h`. -/
@[simp]
theorem restrict_apply (ι : H →ₜ* G) (ρ : ContinuousLift ρbar A) (h : H) :
    ρ.restrict ι h = ρ (ι h) :=
  (rfl)

/-- Restriction along the identity is the identity. -/
@[simp]
theorem restrict_id (ρ : ContinuousLift ρbar A) :
    ρ.restrict (ContinuousMonoidHom.id G) = ρ :=
  ext fun _ ↦ rfl

/-- Restricting along `ι` and then along `ι'` is restricting along `ι ∘ ι'`. -/
@[simp]
theorem restrict_restrict {H' : Type*} [Monoid H'] [TopologicalSpace H']
    (ι : H →ₜ* G) (ι' : H' →ₜ* H) (ρ : ContinuousLift ρbar A) :
    (ρ.restrict ι).restrict ι' = ρ.restrict (ι.comp ι') :=
  ext fun _ ↦ rfl

/-- Restriction commutes with pushforward along a morphism of `\hat{C}_Λ`. -/
theorem restrict_map (ι : H →ₜ* G) (f : A ⟶ B) (ρ : ContinuousLift ρbar A) :
    (ρ.map f).restrict ι = (ρ.restrict ι).map f :=
  ext fun _ ↦ by simp

end Restrict

section Conj

variable {ρbar' : G →* GL n k} (Q : GL n A.obj.left)
  (hQ : ∀ g, ρbar' g = GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) Q * ρbar g *
    (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) Q)⁻¹)

/-- The conjugate `g ↦ Q * ρ g * Q⁻¹` of a continuous lift `ρ` of `ρbar` to `A` by a matrix `Q` over
`A`, a continuous lift of the conjugate of `ρbar` by the reduction of `Q`. -/
def conj (ρ : ContinuousLift ρbar A) : ContinuousLift ρbar' A where
  toMonoidHom := (MulAut.conj Q).toMonoidHom.comp ρ.toMonoidHom
  isLocallyConstant_map_mk' m := by
    simpa [Function.comp_def] using (ρ.isLocallyConstant_map_mk m).comp
      (MulAut.conj (GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)))
        Q))
  map_augmentation_comp' := MonoidHom.ext fun g ↦ by simp [hQ g]

/-- The conjugate of `ρ` by `Q` takes the value `Q * ρ g * Q⁻¹` at `g`. -/
@[simp]
theorem conj_apply (ρ : ContinuousLift ρbar A) (g : G) : ρ.conj Q hQ g = Q * ρ g * Q⁻¹ :=
  (rfl)

/-- Conjugation by the identity matrix is the identity. -/
@[simp]
theorem conj_one (hQ : ∀ g, ρbar g = GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) 1 *
    ρbar g * (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) 1)⁻¹)
    (ρ : ContinuousLift ρbar A) : ρ.conj 1 hQ = ρ :=
  ext fun g ↦ by simp

/-- Conjugating by `Q` and then by `Q'` is conjugating by `Q' * Q`. -/
@[simp]
theorem conj_conj {ρbar'' : G →* GL n k} (Q' : GL n A.obj.left)
    (hQ' : ∀ g, ρbar'' g = GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) Q' *
      ρbar' g * (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) Q')⁻¹)
    (ρ : ContinuousLift ρbar A) :
    (ρ.conj Q hQ).conj Q' hQ' =
      ρ.conj (Q' * Q) fun g ↦ by simp only [hQ', hQ, map_mul, _root_.mul_inv_rev, mul_assoc] :=
  ext fun g ↦ by simp [mul_assoc]

/-- Conjugation commutes with restriction along a continuous homomorphism `ι`. -/
theorem restrict_conj {H : Type*} [Monoid H] [TopologicalSpace H] (ι : H →ₜ* G)
    (ρ : ContinuousLift ρbar A) :
    (ρ.conj Q hQ).restrict ι = (ρ.restrict ι).conj Q fun h ↦ hQ (ι h) :=
  ext fun h ↦ by simp

/-- Conjugation commutes with pushforward along a morphism `f` of `\hat{C}_Λ`: the pushforward of
the conjugate by `Q` is the conjugate of the pushforward by the image of `Q`. -/
theorem map_conj (f : A ⟶ B) (ρ : ContinuousLift ρbar A) :
    (ρ.conj Q hQ).map f =
      (ρ.map f).conj (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) Q)
        (by simpa using hQ) :=
  ext fun g ↦ by simp

/-- **Change of basis.** Conjugation by a matrix `Q` over `A` identifies the continuous lifts of
`ρbar` to `A` with those of the conjugate of `ρbar` by the reduction of `Q`. -/
def conjEquiv : ContinuousLift ρbar A ≃ ContinuousLift ρbar' A where
  toFun := conj Q hQ
  invFun := conj Q⁻¹ fun g ↦ by simp [hQ g, mul_assoc]
  left_inv ρ := by simp
  right_inv ρ := by simp

@[simp]
theorem conjEquiv_apply (ρ : ContinuousLift ρbar A) : conjEquiv Q hQ ρ = ρ.conj Q hQ :=
  (rfl)

@[simp]
theorem conjEquiv_symm_apply (ρ : ContinuousLift ρbar' A) :
    (conjEquiv Q hQ).symm ρ = ρ.conj Q⁻¹ fun g ↦ by simp [hQ g, mul_assoc] :=
  (rfl)

end Conj

end ContinuousLift

section Artinian

variable {ρbar : G →* GL n k} {A B : ArtinLocalAlg Λ k}

/-- Lifts of `ρbar` to an object `B` of `C_Λ` are the continuous lifts of `ρbar` to `B` regarded as
an object of `\hat{C}_Λ`: a power of the maximal ideal of `B` vanishes, so a homomorphism to
`GL n B` is locally constant exactly when its reductions modulo all powers of `𝔪_B` are. -/
def Lift.equivContinuousLift :
    Lift ρbar B ≃ ContinuousLift ρbar ((toCompleteLocalAlg Λ k).obj B) where
  toFun ρ :=
    { toMonoidHom := ρ.toMonoidHom
      isLocallyConstant_map_mk' := fun _ ↦ ρ.isLocallyConstant.comp _
      map_augmentation_comp' := by
        rw [augmentation_toCompleteLocalAlg_obj]
        exact ρ.map_augmentation_comp' }
  invFun ρ :=
    { toMonoidHom := ρ.toMonoidHom
      isLocallyConstant' := by
        have : IsArtinianRing ((toCompleteLocalAlg Λ k).obj B).obj.left :=
          B.property.isArtinianRing
        obtain ⟨m, hm⟩ := TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_ker
          (RingHom.id ((toCompleteLocalAlg Λ k).obj B).obj.left)
        have h := ρ.isLocallyConstant_map_of_pow_le_ker _ hm
        simp only [GeneralLinearGroup.map_id, MonoidHom.id_apply] at h
        -- `B` and its image in `\hat{C}_Λ` have the same carrier.
        exact h
      map_augmentation_comp' := by
        rw [← augmentation_toCompleteLocalAlg_obj]
        exact ρ.map_augmentation_comp' }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The continuous lift attached to a lift to an object of `C_Λ` has the same matrix entries. -/
@[simp]
theorem Lift.equivContinuousLift_apply (ρ : Lift ρbar B) (g : G) (i j : n) :
    Lift.equivContinuousLift ρ g i j = ρ g i j :=
  (rfl)

/-- The lift attached to a continuous lift to an object of `C_Λ` has the same matrix entries. -/
@[simp]
theorem Lift.equivContinuousLift_symm_apply
    (ρ : ContinuousLift ρbar ((toCompleteLocalAlg Λ k).obj B)) (g : G) (i j : n) :
    Lift.equivContinuousLift.symm ρ g i j = ρ g i j :=
  (rfl)

/-- The identification of lifts with continuous lifts commutes with pushforward along a morphism
of `C_Λ`. -/
theorem Lift.equivContinuousLift_map (f : A ⟶ B) (ρ : Lift ρbar A) :
    Lift.equivContinuousLift (Lift.map f ρ) =
      (Lift.equivContinuousLift ρ).map ((toCompleteLocalAlg Λ k).map f) :=
  ContinuousLift.ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by
    rw [Lift.equivContinuousLift_apply, Lift.map_apply, GeneralLinearGroup.map_apply,
      ContinuousLift.map_apply, GeneralLinearGroup.map_apply, Lift.equivContinuousLift_apply]
    -- The inclusion `C_Λ ⥤ \hat{C}_Λ` does not change the underlying algebra map.
    exact (DFunLike.congr_fun (toCompleteLocalAlg_map_hom_left_hom f) (ρ g i j)).symm

end Artinian

namespace ContinuousLift

variable {ρbar : G →* GL n k} {A : CompleteLocalAlg Λ k}

section Truncation

/-- The *truncation* of a continuous lift `ρ` to `A` at level `m`: its reduction modulo
`𝔪_A ^ (m + 1)`, a lift of `ρbar` to the object `A ⧸ 𝔪_A ^ (m + 1)` of `C_Λ`. -/
noncomputable def truncation (ρ : ContinuousLift ρbar A) (m : ℕ) : Lift ρbar (A.truncation m) where
  toMonoidHom := (GeneralLinearGroup.map
    (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)))).comp ρ.toMonoidHom
  isLocallyConstant' := ρ.isLocallyConstant_map_mk m
  map_augmentation_comp' := MonoidHom.ext fun g ↦ by
    rw [← ρ.map_augmentation_apply g]
    exact GeneralLinearGroup.ext fun i j ↦ A.augmentation_truncation_mk m _

/-- The entries of the truncation of a continuous lift at level `m` are the classes modulo
`𝔪_A ^ (m + 1)` of its entries. -/
@[simp]
theorem truncation_apply (ρ : ContinuousLift ρbar A) (m : ℕ) (g : G) (i j : n) :
    ρ.truncation m g i j = Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) (ρ g i j) :=
  (rfl)

/-- Reduction of a continuous lift is entrywise reduction of its matrices. -/
theorem truncation_apply_eq_map (ρ : ContinuousLift ρbar A) (m : ℕ) (g : G) :
    ρ.truncation m g = GeneralLinearGroup.map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A.obj.left ^ (m + 1))) (ρ g) :=
  GeneralLinearGroup.ext fun i j ↦ truncation_apply ρ m g i j

/-- The matrix of the truncation at level `m` is the image of the matrix of `ρ` under the quotient
map `f`, regarded as a map of `Λ`-algebras to the ring underlying `A.truncation m`. With `f` in this
form, ring identities between matrices over `A` can be transported to the truncation. -/
theorem coe_truncation_apply (ρ : ContinuousLift ρbar A) (m : ℕ) (g : G)
    (f : A.obj.left →ₐ[Λ] (A.truncation m).obj.left)
    (hf : ∀ x, f x = Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) x) :
    (ρ.truncation m g : Matrix n n (A.truncation m).obj.left) =
      (ρ g : Matrix n n A.obj.left).map f :=
  Matrix.ext fun i j ↦ by rw [truncation_apply, Matrix.map_apply, hf]

/-- The truncation at level `m` of `(ρ g - 1) ^ j` is the image of `(ρ g - 1) ^ j` under the
quotient map `f`. -/
theorem coe_truncation_apply_sub_one_pow (ρ : ContinuousLift ρbar A) (m : ℕ) (g : G)
    (f : A.obj.left →ₐ[Λ] (A.truncation m).obj.left)
    (hf : ∀ x, f x = Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) x) (j : ℕ) :
    ((ρ.truncation m g : Matrix n n (A.truncation m).obj.left) - 1) ^ j =
      (((ρ g : Matrix n n A.obj.left) - 1) ^ j).map f := by
  rw [ρ.coe_truncation_apply m g f hf, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply,
    map_pow, map_sub, map_one]

/-- The truncations of a continuous lift are compatible with the transition morphisms between the
truncations of `A`. -/
@[simp]
theorem map_truncationMap_truncation (ρ : ContinuousLift ρbar A) {m m' : ℕ} (h : m ≤ m') :
    Lift.map (A.truncationMap h) (ρ.truncation m') = ρ.truncation m :=
  Lift.ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by
    rw [Lift.map_apply, GeneralLinearGroup.map_apply, truncation_apply, truncation_apply]
    exact A.truncationMap_hom_left_hom_mk h (ρ g i j)

/-- Pushing a continuous lift forward along the quotient morphism `A ⟶ A ⧸ 𝔪_A ^ (m + 1)` gives
its truncation at level `m`. -/
theorem map_toTruncation (ρ : ContinuousLift ρbar A) (m : ℕ) :
    ρ.map (A.toTruncation m) = Lift.equivContinuousLift (ρ.truncation m) :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by
    rw [Lift.equivContinuousLift_apply, truncation_apply, map_apply, GeneralLinearGroup.map_apply]
    exact A.toTruncation_hom_left_hom_apply m (ρ g i j)

/-- The truncations of a continuous lift and of its pushforward along a morphism `f : A ⟶ B` are
related by the morphism `truncationHom f h` of truncations induced by `f`. -/
@[simp]
theorem map_truncationHom_truncation {B : CompleteLocalAlg Λ k} (ρ : ContinuousLift ρbar A)
    (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) :
    Lift.map (CompleteLocalAlg.truncationHom f h) (ρ.truncation m) = (ρ.map f).truncation m' :=
  Lift.ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by
    rw [Lift.map_apply, GeneralLinearGroup.map_apply, truncation_apply, truncation_apply, map_apply,
      GeneralLinearGroup.map_apply]
    exact CompleteLocalAlg.truncationHom_hom_left_hom_mk f h (ρ g i j)

/-- A continuous lift is determined by its truncations, as `A` is separated for the `𝔪_A`-adic
topology. -/
theorem ext_of_truncation {ρ ρ' : ContinuousLift ρbar A}
    (h : ∀ m, ρ.truncation m = ρ'.truncation m) : ρ = ρ' :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦
    CompleteLocalAlg.eq_of_forall_toTruncation_eq fun m ↦ by
      have hm := congrArg (fun σ : Lift ρbar (A.truncation m) ↦ σ g i j) (h m)
      simp only [truncation_apply] at hm
      rw [A.toTruncation_hom_left_hom_apply, A.toTruncation_hom_left_hom_apply]
      -- The Artinian truncation and its image in `\hat{C}_Λ` have the same carrier.
      exact hm

/-- The truncations of the restriction of a continuous lift are the restrictions of its
truncations. -/
@[simp]
theorem truncation_restrict {H : Type*} [Monoid H] [TopologicalSpace H] (ι : H →ₜ* G)
    (ρ : ContinuousLift ρbar A) (m : ℕ) :
    (ρ.restrict ι).truncation m = (ρ.truncation m).restrict ι :=
  Lift.ext fun g ↦ by
    rw [truncation_apply_eq_map, restrict_apply, Lift.restrict_apply, truncation_apply_eq_map]

end Truncation

section Gluing

-- The ring underlying `A.truncation m` is `A ⧸ 𝔪_A ^ (m + 1)` by definition of `truncation`. The
-- steps below closed by `exact` or `rfl` across the two use only this identification.

omit [Fintype n] [DecidableEq n] in
/-- Matrices over `A` with the same reductions modulo all powers `𝔪_A ^ (m + 1)` are equal. -/
private theorem matrix_eq_of_forall_map_mk_eq {M M' : Matrix n n A.obj.left}
    (h : ∀ m, M.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) =
      M'.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)))) : M = M' :=
  Matrix.ext fun i j ↦ CompleteLocalAlg.eq_of_forall_toTruncation_eq fun m ↦ by
    rw [A.toTruncation_hom_left_hom_apply, A.toTruncation_hom_left_hom_apply]
    exact congrFun₂ (h m) i j

omit [Fintype n] [DecidableEq n] in
/-- A family of matrices over the truncations of `A` compatible with the transition morphisms
consists of the reductions of a matrix over `A`. -/
private theorem exists_map_mk_eq (x : ∀ m, Matrix n n (A.truncation m).obj.left)
    (hx : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), (x m').map (A.truncationMap h).hom.left.hom = x m) :
    ∃ M : Matrix n n A.obj.left,
      ∀ m, M.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) = x m := by
  choose a ha using fun i j ↦
    A.exists_forall_toTruncation_eq (fun m ↦ x m i j) fun _ _ h ↦ congrFun₂ (hx h) i j
  exact ⟨Matrix.of a, fun m ↦ Matrix.ext fun i j ↦
    (A.toTruncation_hom_left_hom_apply m (a i j)).symm.trans (ha i j m)⟩

variable (ρ : ∀ m, Lift ρbar (A.truncation m))
  (hρ : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), Lift.map (A.truncationMap h) (ρ m') = ρ m)

include hρ in
/-- The values at `g` of a compatible family of lifts to the truncations are compatible. -/
private theorem map_apply_eq (g : G) ⦃m m' : ℕ⦄ (h : m ≤ m') :
    (ρ m' g : Matrix n n (A.truncation m').obj.left).map (A.truncationMap h).hom.left.hom =
      ρ m g := by
  rw [← hρ h, Lift.map_apply]
  exact Matrix.ext fun i j ↦ (GeneralLinearGroup.map_apply _ i j _).symm

include hρ in
/-- The inverses of the values at `g` of a compatible family of lifts to the truncations are
compatible. -/
private theorem map_inv_apply_eq (g : G) ⦃m m' : ℕ⦄ (h : m ≤ m') :
    (((ρ m' g)⁻¹ : GL n (A.truncation m').obj.left) : Matrix n n (A.truncation m').obj.left).map
        (A.truncationMap h).hom.left.hom =
      (((ρ m g)⁻¹ : GL n (A.truncation m).obj.left) : Matrix n n (A.truncation m).obj.left) := by
  rw [← hρ h, Lift.map_apply, ← MonoidHom.map_inv]
  exact Matrix.ext fun i j ↦ (GeneralLinearGroup.map_apply _ i j _).symm

/-- The matrix over `A` reducing to the values at `g` of a compatible family of lifts. -/
private noncomputable def glueVal (g : G) : Matrix n n A.obj.left :=
  (exists_map_mk_eq _ (map_apply_eq ρ hρ g)).choose

/-- The matrix over `A` reducing to the inverses of the values at `g` of a compatible family of
lifts. -/
private noncomputable def glueInv (g : G) : Matrix n n A.obj.left :=
  (exists_map_mk_eq _ (map_inv_apply_eq ρ hρ g)).choose

private theorem map_mk_glueVal (g : G) (m : ℕ) :
    (glueVal ρ hρ g).map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) =
      (ρ m g : Matrix n n (A.truncation m).obj.left) :=
  (exists_map_mk_eq _ (map_apply_eq ρ hρ g)).choose_spec m

private theorem map_mk_glueInv (g : G) (m : ℕ) :
    (glueInv ρ hρ g).map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) =
      (((ρ m g)⁻¹ : GL n (A.truncation m).obj.left) : Matrix n n (A.truncation m).obj.left) :=
  (exists_map_mk_eq _ (map_inv_apply_eq ρ hρ g)).choose_spec m

/-- The homomorphism `G →* GL n A` glued from a compatible family of lifts to the truncations.
Each identity is checked modulo every `𝔪_A ^ (m + 1)`, where it is the corresponding identity in
`GL n (A ⧸ 𝔪_A ^ (m + 1))`; the carrier of the truncation `A.truncation m` is this quotient ring by
definition. -/
private noncomputable def glueHom : G →* GL n A.obj.left where
  toFun g :=
    { val := glueVal ρ hρ g
      inv := glueInv ρ hρ g
      val_inv := matrix_eq_of_forall_map_mk_eq fun m ↦ by
        rw [Matrix.map_mul, map_mk_glueVal, map_mk_glueInv, Matrix.map_one _ (map_zero _)
          (map_one _)]
        exact (ρ m g).mul_inv
      inv_val := matrix_eq_of_forall_map_mk_eq fun m ↦ by
        rw [Matrix.map_mul, map_mk_glueVal, map_mk_glueInv, Matrix.map_one _ (map_zero _)
          (map_one _)]
        exact (ρ m g).inv_mul }
  map_one' := Units.ext <| matrix_eq_of_forall_map_mk_eq fun m ↦ by
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), map_mk_glueVal, map_one]
    exact Units.val_one
  map_mul' g g' := Units.ext <| matrix_eq_of_forall_map_mk_eq fun m ↦ by
    rw [Units.val_mul, Matrix.map_mul, map_mk_glueVal, map_mk_glueVal, map_mk_glueVal, map_mul,
      Units.val_mul]
    rfl

/-- The reductions of the glued homomorphism are the members of the family. -/
private theorem map_mk_glueHom_apply (m : ℕ) (g : G) :
    GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)))
      (glueHom ρ hρ g) = ρ m g :=
  Units.ext (map_mk_glueVal ρ hρ g m)

/-- The continuous lift glued from a compatible family of lifts to the truncations of `A`. -/
private noncomputable def glue : ContinuousLift ρbar A where
  toMonoidHom := glueHom ρ hρ
  isLocallyConstant_map_mk' m := by
    rw [show (fun g ↦ _) = ⇑(ρ m) from funext (map_mk_glueHom_apply ρ hρ m)]
    exact (ρ m).isLocallyConstant
  map_augmentation_comp' := MonoidHom.ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by
    -- Reduce to `k` through the first truncation `A ⧸ 𝔪_A`.
    have h := congrArg (fun a : GL n (A.truncation 0).obj.left ↦
      (A.truncation 0).augmentation (a i j)) (map_mk_glueHom_apply ρ hρ 0 g)
    simpa [A.augmentation_truncation_mk] using h

private theorem truncation_glue (m : ℕ) : (glue ρ hρ).truncation m = ρ m :=
  Lift.ext (map_mk_glueHom_apply ρ hρ m)

variable (ρbar A) in
/-- **Continuous lifts are compatible families of lifts to the truncations.** Taking truncations
identifies the continuous lifts of `ρbar` to `A` with the families of lifts to the truncations
`A ⧸ 𝔪_A ^ (m + 1)` compatible with the transition morphisms: the framed lifting functor takes `A`
to the limit of its values on the truncations. -/
noncomputable def truncationEquiv : ContinuousLift ρbar A ≃
    {ρ : ∀ m, Lift ρbar (A.truncation m) //
      ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), Lift.map (A.truncationMap h) (ρ m') = ρ m} where
  toFun ρ := ⟨ρ.truncation, fun _ _ h ↦ ρ.map_truncationMap_truncation h⟩
  invFun ρ := glue ρ.val ρ.property
  left_inv _ := ext_of_truncation (truncation_glue _ _)
  right_inv _ := Subtype.ext (funext (truncation_glue _ _))

/-- The family attached to a continuous lift consists of its truncations. -/
@[simp]
theorem coe_truncationEquiv_apply (ρ : ContinuousLift ρbar A) (m : ℕ) :
    (truncationEquiv ρbar A ρ).val m = ρ.truncation m :=
  (rfl)

/-- The continuous lift attached to a compatible family has the members of the family as its
truncations. -/
@[simp]
theorem truncation_truncationEquiv_symm_apply
    (ρ : {ρ : ∀ m, Lift ρbar (A.truncation m) //
      ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), Lift.map (A.truncationMap h) (ρ m') = ρ m}) (m : ℕ) :
    ((truncationEquiv ρbar A).symm ρ).truncation m = ρ.val m :=
  truncation_glue _ _ m

end Gluing

section Quotient

/-! ### Restriction along a quotient map -/

/-- Restriction along a surjective homomorphism is injective. -/
theorem restrict_injective {H : Type*} [Monoid H] [TopologicalSpace H] {ι : H →ₜ* G}
    (hι : Function.Surjective ι) :
    Function.Injective
      (restrict ι : ContinuousLift ρbar A → ContinuousLift (ρbar.comp (ι : H →* G)) A) :=
  fun ρ ρ' h ↦ ext <| hι.forall.mpr fun x ↦ by
    rw [← restrict_apply, h, restrict_apply]

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
  {ρ₀ : Γ →* GL n k}

/-- A continuous lift is trivial on a subgroup exactly when all its truncations are. -/
theorem le_ker_iff_forall_truncation {P : Subgroup Γ} {ρ : ContinuousLift ρ₀ A} :
    P ≤ ρ.toMonoidHom.ker ↔ ∀ m, P ≤ (ρ.truncation m).toMonoidHom.ker := by
  -- Compare `ρ x` with `ρ 1`, so that both sides reduce to values of `ρ` and its truncations.
  refine ⟨fun h m x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx' : ρ x = ρ 1 := (h hx).trans (map_one ρ).symm
    rw [MonoidHom.mem_ker, Lift.coe_toMonoidHom, ← map_one (ρ.truncation m),
      truncation_apply_eq_map, truncation_apply_eq_map, hx']
  · rw [MonoidHom.mem_ker, coe_toMonoidHom, ← map_one ρ]
    refine Units.ext (matrix_eq_of_forall_map_mk_eq fun m ↦ ?_)
    have hx' : ρ.truncation m x = ρ.truncation m 1 := (h m hx).trans (map_one _).symm
    rw [truncation_apply_eq_map, truncation_apply_eq_map] at hx'
    simpa only [GeneralLinearGroup.val_map_apply] using congrArg Units.val hx'

/-- **Continuous lifts stay trivial on pro-`ℓ` subgroups.** If `ℓ` is nonzero in `k`, a continuous
lift of `ρ₀` is trivial on every pro-`ℓ` subgroup on which `ρ₀` is trivial. -/
theorem le_ker_of_isProP {P : Subgroup Γ} {ℓ : ℕ} (hP : IsProP ℓ P) (hℓ : (ℓ : k) ≠ 0)
    (hρ₀ : P ≤ ρ₀.ker) (ρ : ContinuousLift ρ₀ A) : P ≤ ρ.toMonoidHom.ker :=
  le_ker_iff_forall_truncation.mpr fun m ↦ (ρ.truncation m).le_ker_of_isProP hP hℓ hρ₀

/-- **Continuous lifts through a quotient map.** For a quotient map `ι : Δ →ₜ* Γ` of topological
groups, a continuous lift of `ρ₀ ∘ ι` is the restriction of a continuous lift of `ρ₀` exactly when
it is trivial on the kernel of `ι`. -/
theorem exists_restrict_eq_iff {ι : Δ →ₜ* Γ} (hι : Topology.IsQuotientMap ι)
    {ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A} :
    (∃ ρ' : ContinuousLift ρ₀ A, ρ'.restrict ι = ρ) ↔
      (ι : Δ →* Γ).ker ≤ ρ.toMonoidHom.ker := by
  simp only [le_ker_iff_forall_truncation, ← Lift.exists_restrict_eq_iff hι]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ρ', rfl⟩ m
    exact ⟨ρ'.truncation m, (truncation_restrict ι ρ' m).symm⟩
  -- Glue the lifts of `ρ₀` that restrict to the truncations of `ρ`.
  choose ρ' hρ' using h
  refine ⟨(truncationEquiv ρ₀ A).symm ⟨ρ', fun m m' hm ↦
    Lift.restrict_injective hι.surjective ?_⟩, ext_of_truncation fun m ↦ ?_⟩
  · rw [Lift.restrict_map, hρ', hρ', map_truncationMap_truncation]
  · rw [truncation_restrict, truncation_truncationEquiv_symm_apply, hρ']

/-- **Restriction along a quotient map is bijective** when every continuous lift of `ρ₀ ∘ ι` is
trivial on the kernel of `ι`. -/
noncomputable def restrictEquiv {ι : Δ →ₜ* Γ} (hι : Topology.IsQuotientMap ι)
    (h : ∀ ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A, (ι : Δ →* Γ).ker ≤ ρ.toMonoidHom.ker) :
    ContinuousLift ρ₀ A ≃ ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A :=
  Equiv.ofBijective (restrict ι)
    ⟨restrict_injective hι.surjective, fun ρ ↦ (exists_restrict_eq_iff hι).mpr (h ρ)⟩

variable {ι : Δ →ₜ* Γ} (hι : Topology.IsQuotientMap ι)
  (h : ∀ ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A, (ι : Δ →* Γ).ker ≤ ρ.toMonoidHom.ker)

/-- The bijection `restrictEquiv` is restriction along `ι`. -/
@[simp]
theorem restrictEquiv_apply (ρ : ContinuousLift ρ₀ A) : restrictEquiv hι h ρ = ρ.restrict ι :=
  (rfl)

/-- The continuous lift of `ρ₀` attached to `ρ` by the inverse of `restrictEquiv` restricts to
`ρ`. -/
@[simp]
theorem restrict_restrictEquiv_symm (ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A) :
    ((restrictEquiv hι h).symm ρ).restrict ι = ρ := by
  rw [← restrictEquiv_apply hι h, Equiv.apply_symm_apply]

/-- The continuous lift of `ρ₀` attached to `ρ` by the inverse of `restrictEquiv` takes the value
`ρ x` at `ι x`. -/
@[simp]
theorem restrictEquiv_symm_apply_apply (ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A) (x : Δ) :
    (restrictEquiv hι h).symm ρ (ι x) = ρ x := by
  rw [← restrict_apply, restrict_restrictEquiv_symm]

end Quotient

end ContinuousLift

variable (ρbar : G →* GL n k)

variable (Λ) in
/-- The *framed lifting functor* `\hat{C}_Λ ⥤ Type` of the residual representation `ρbar` on the
complete coefficient category, sending `A` to the continuous lifts of `ρbar` to `A` and a morphism
to pushforward of continuous lifts. -/
-- Exposed so that `(continuousLiftFunctor Λ ρbar).obj A` unfolds to `ContinuousLift ρbar A` in
-- statements.
@[expose] def continuousLiftFunctor : CompleteLocalAlg Λ k ⥤ Type (max w v x) where
  obj A := ContinuousLift ρbar A
  map f := TypeCat.ofHom (ContinuousLift.map f)
  map_id A := by
    ext ρ : 3
    exact ContinuousLift.map_id ρ
  map_comp f f' := by
    ext ρ : 3
    exact ContinuousLift.map_comp f f' ρ

variable (Λ) in
@[simp]
theorem continuousLiftFunctor_obj (A : CompleteLocalAlg Λ k) :
    (continuousLiftFunctor Λ ρbar).obj A = ContinuousLift ρbar A :=
  (rfl)

variable (Λ) in
@[simp]
theorem continuousLiftFunctor_map_apply {A B : CompleteLocalAlg Λ k} (f : A ⟶ B)
    (ρ : ContinuousLift ρbar A) :
    (continuousLiftFunctor Λ ρbar).map f ρ = ContinuousLift.map f ρ :=
  (rfl)

variable (Λ) in
/-- The framed lifting functor on the Artinian coefficient category `C_Λ` is the restriction of the
framed lifting functor on `\hat{C}_Λ` along the inclusion `C_Λ ⥤ \hat{C}_Λ`. -/
def liftFunctorIsoContinuousLiftFunctor :
    liftFunctor Λ ρbar ≅ toCompleteLocalAlg Λ k ⋙ continuousLiftFunctor Λ ρbar :=
  NatIso.ofComponents (fun _ ↦ Lift.equivContinuousLift.toIso) fun f ↦ by
    ext ρ : 3
    exact Lift.equivContinuousLift_map f ρ

variable (Λ) in
/-- The components of `liftFunctorIsoContinuousLiftFunctor` are the bijections
`Lift.equivContinuousLift`. -/
@[simp]
theorem liftFunctorIsoContinuousLiftFunctor_hom_app_apply (B : ArtinLocalAlg Λ k)
    (ρ : Lift ρbar B) :
    ConcreteCategory.hom (X := (liftFunctor Λ ρbar).obj B)
        (Y := (continuousLiftFunctor Λ ρbar).obj ((toCompleteLocalAlg Λ k).obj B))
        ((liftFunctorIsoContinuousLiftFunctor Λ ρbar).hom.app B) ρ =
      Lift.equivContinuousLift ρ :=
  (rfl)

variable (Λ) in
/-- The inverse components of `liftFunctorIsoContinuousLiftFunctor` are the inverses of the
bijections `Lift.equivContinuousLift`. -/
@[simp]
theorem liftFunctorIsoContinuousLiftFunctor_inv_app_apply (B : ArtinLocalAlg Λ k)
    (ρ : ContinuousLift ρbar ((toCompleteLocalAlg Λ k).obj B)) :
    ConcreteCategory.hom (X := (continuousLiftFunctor Λ ρbar).obj ((toCompleteLocalAlg Λ k).obj B))
        (Y := (liftFunctor Λ ρbar).obj B)
        ((liftFunctorIsoContinuousLiftFunctor Λ ρbar).inv.app B) ρ =
      Lift.equivContinuousLift.symm ρ :=
  (rfl)

end TauCeti.Deformation
