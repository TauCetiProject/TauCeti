/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
import TauCeti.RepresentationTheory.Langlands.LHom.Diagonalizable
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# L-homomorphisms into `GL₁`

Let `E` be a topological ring and let `W` be a topological group acting trivially on `GL₁` over `E`.
The coordinate ring of `GL₁` is `E[ℤ]`, and the group of its points is `Eˣ` as a topological group.
We classify the L-homomorphisms to the L-group `Eˣ × W` of `GL₁` from two L-groups.

* From the L-group of the trivial group they are the continuous characters `χ : W → Eˣ`. The point
  homomorphism of `χ` is `(1, w) ↦ (χ w, w)`. Only the trivial character comes from an equivariant
  homomorphism of groups, so the cocycle in the definition of an L-homomorphism is not redundant.
* From the L-group of `GL₁`, over a domain, they are the pairs `(n, χ)` of an integer and a
  continuous character. The point homomorphism of `(n, χ)` is `(z, w) ↦ (z ^ n * χ w, w)`.

Over a field of characteristic zero all these L-homomorphisms are admissible, by
`TauCeti.Langlands.LHom.isAdmissible_of_diagonalizable`.

## Main definitions

* `TauCeti.Langlands.LHom.characterEquiv`: the L-homomorphisms from the L-group of the trivial
  group to that of `GL₁` are the continuous characters of `W`.
* `TauCeti.Langlands.LHom.multiplicativeGroupEquiv`: the L-homomorphisms from the L-group of `GL₁`
  to itself are the pairs of an exponent and a continuous character of `W`.

## Main results

* `TauCeti.Langlands.LHom.exists_ofEquivariant_eq_characterEquiv_symm_iff`: only the trivial
  character comes from an equivariant homomorphism.
* `TauCeti.Langlands.LHom.unitsContinuousMulEquiv_pointHom_left`: the formula for the point
  homomorphism of `(n, χ)`.
* `TauCeti.Langlands.LHom.multiplicativeGroupEquiv_comp`: the composite of `(n, χ)` and `(n', χ')`
  is `(n' * n, χ ^ n' * χ')`.

## References

* A. Borel, *Automorphic L-functions*, §§9, 15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut A}

/-- The coordinate ring of `GL₁`, as the diagonalizable group with character group `ℤ`. -/
local notation "𝒪(𝔾ₘ," E ")" => _root_.CommHopfAlgCat.of E (MonoidAlgebra E (Multiplicative ℤ))

variable (E W) in
/-- For the trivial action on `GL₁`, the continuous crossed cocycles are the continuous characters
`W → Eˣ`. -/
def characterCocycleEquiv :
    {a : CrossedCocycle (pointsAction (1 : W →* Aut 𝒪(𝔾ₘ,E)) E) // Continuous a} ≃ (W →ₜ* Eˣ) :=
  ((CrossedCocycle.mapEquiv (α := pointsAction (1 : W →* Aut 𝒪(𝔾ₘ,E)) E)
    (α' := (1 : W →* MulAut Eˣ)) (unitsContinuousMulEquiv E E).toMulEquiv
      fun _ _ ↦ by simp only [pointsAction_one, _root_.one_apply, MulAut.one_apply]).subtypeEquiv
        fun _ ↦ by
          refine (CrossedCocycle.continuous_mapEquiv_iff _ ?_ ?_).symm
          exacts [(unitsContinuousMulEquiv E E).continuous,
            (unitsContinuousMulEquiv E E).symm.continuous]).trans
    CrossedCocycle.equivContinuousMonoidHom

/-- The character of a cocycle takes the units of its values. -/
@[simp]
theorem characterCocycleEquiv_apply
    (a : {a : CrossedCocycle (pointsAction (1 : W →* Aut 𝒪(𝔾ₘ,E)) E) // Continuous a}) (w : W) :
    characterCocycleEquiv E W a w = unitsContinuousMulEquiv E E (a.val w) := by
  rw [characterCocycleEquiv, Equiv.trans_apply, CrossedCocycle.equivContinuousMonoidHom_apply,
    Equiv.subtypeEquiv_apply, CrossedCocycle.mapEquiv_apply, ContinuousMulEquiv.toMulEquiv_eq_coe,
    ContinuousMulEquiv.coe_toMulEquiv]

/-- The cocycle of a character takes the points of its values. -/
@[simp]
theorem characterCocycleEquiv_symm_apply (χ : W →ₜ* Eˣ) (w : W) :
    ((characterCocycleEquiv E W).symm χ).val w = (unitsContinuousMulEquiv E E).symm (χ w) := by
  rw [ContinuousMulEquiv.eq_symm_apply, ← characterCocycleEquiv_apply, Equiv.apply_symm_apply]

/-- **The L-homomorphisms from the L-group of the trivial group to that of `GL₁`** are the
continuous characters `W → Eˣ`. The trivial group is given by a terminal object `A` of the category
of commutative Hopf algebras, for example the base ring by `CommHopfAlgCat.isTerminalSelf`. -/
def characterEquiv (hA : Limits.IsTerminal A) :
    LHom σ (1 : W →* Aut 𝒪(𝔾ₘ,E)) ≃ (W →ₜ* Eˣ) :=
  (equivCocycle hA).trans (characterCocycleEquiv E W)

/-- The character of an L-homomorphism takes the units of the values of the cocycle. -/
@[simp]
theorem characterEquiv_apply (hA : Limits.IsTerminal A) (φ : LHom σ (1 : W →* Aut 𝒪(𝔾ₘ,E)))
    (w : W) : characterEquiv hA φ w = unitsContinuousMulEquiv E E (φ.cocycle w) := by
  rw [characterEquiv, Equiv.trans_apply, characterCocycleEquiv_apply, coe_equivCocycle_apply]

/-- The homomorphism of groups in the L-homomorphism of a character is trivial. -/
@[simp]
theorem characterEquiv_symm_hom (hA : Limits.IsTerminal A) (χ : W →ₜ* Eˣ) :
    ((characterEquiv (σ := σ) hA).symm χ).hom = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom E A).comp (Bialgebra.counitBialgHom E _)) := by
  rw [characterEquiv, Equiv.symm_trans_apply, equivCocycle_symm_apply, ofCocycle_hom]

/-- The cocycle in the L-homomorphism of a character takes the points of its values. -/
@[simp]
theorem characterEquiv_symm_cocycle_apply (hA : Limits.IsTerminal A) (χ : W →ₜ* Eˣ) (w : W) :
    ((characterEquiv (σ := σ) hA).symm χ).cocycle w = (unitsContinuousMulEquiv E E).symm (χ w) := by
  rw [ContinuousMulEquiv.eq_symm_apply, ← characterEquiv_apply hA, Equiv.apply_symm_apply]

/-- The point homomorphism of a character `χ` takes `(1, w)` to `(χ w, w)`. -/
@[simp]
theorem pointHom_characterEquiv_symm_apply (hA : Limits.IsTerminal A) (χ : W →ₜ* Eˣ)
    (x : LGroup σ E) : ((characterEquiv (σ := σ) hA).symm χ).pointHom x =
      ⟨(unitsContinuousMulEquiv E E).symm (χ x.right), x.right⟩ := by
  rw [characterEquiv, Equiv.symm_trans_apply, equivCocycle_symm_apply, pointHom_ofCocycle_apply,
    characterCocycleEquiv_symm_apply]

/-- **Only the trivial character comes from an equivariant homomorphism of groups.** So the cocycle
is not redundant in the definition of an L-homomorphism. -/
theorem exists_ofEquivariant_eq_characterEquiv_symm_iff (hA : Limits.IsTerminal A) (χ : W →ₜ* Eˣ) :
    (∃ f hf, ofEquivariant f hf = (characterEquiv (σ := σ) hA).symm χ) ↔ χ = 1 := by
  have h (φ : LHom σ (1 : W →* Aut 𝒪(𝔾ₘ,E))) : characterEquiv hA φ = 1 ↔ φ.cocycle = 1 := by
    simp [ContinuousMonoidHom.ext_iff, CrossedCocycle.ext_iff]
  rw [← (characterEquiv (σ := σ) hA).apply_symm_apply χ, h, Equiv.symm_apply_apply]
  exact ⟨fun ⟨f, hf, hφ⟩ ↦ by rw [← hφ, ofEquivariant_cocycle], fun hφ ↦
    let ⟨hf, hφ⟩ := exists_ofEquivariant_eq hφ
    ⟨_, hf, hφ⟩⟩

section PowerMap

variable [IsDomain E]

/-- **The L-homomorphisms from the L-group of `GL₁` to itself**, over a topological domain, are the
pairs `(n, χ)` of an integer and a continuous character `W → Eˣ`. The homomorphism of groups is
`z ↦ z ^ n` and the cocycle is `χ`. -/
def multiplicativeGroupEquiv :
    LHom (1 : W →* Aut 𝒪(𝔾ₘ,E)) (1 : W →* Aut 𝒪(𝔾ₘ,E)) ≃ ℤ × (W →ₜ* Eˣ) :=
  equivMapDomain.trans <| .prodCongr
    ((Equiv.subtypeUnivEquiv fun _ _ ↦ by simp).trans <|
      (zpowersHom (Multiplicative ℤ)).symm.trans Multiplicative.toAdd)
    (characterCocycleEquiv E W)

/-- The exponent `n` of an L-homomorphism is the image of the generator `1` under the homomorphism
of character groups. -/
theorem ofAdd_multiplicativeGroupEquiv_fst
    (φ : LHom (1 : W →* Aut 𝒪(𝔾ₘ,E)) (1 : W →* Aut 𝒪(𝔾ₘ,E))) :
    Multiplicative.ofAdd (multiplicativeGroupEquiv φ).fst =
      MonoidAlgebra.mapDomainOfBialgHom φ.hom.hom (.ofAdd 1) := by
  rw [multiplicativeGroupEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Equiv.trans_apply, Equiv.trans_apply, ofAdd_toAdd, zpowersHom_symm_apply,
    Equiv.subtypeUnivEquiv_apply, coe_equivMapDomain_fst]

/-- The homomorphism of character groups of an L-homomorphism is multiplication by its exponent. -/
theorem mapDomainOfBialgHom_eq_zpowersHom_multiplicativeGroupEquiv_fst
    (φ : LHom (1 : W →* Aut 𝒪(𝔾ₘ,E)) (1 : W →* Aut 𝒪(𝔾ₘ,E))) :
    MonoidAlgebra.mapDomainOfBialgHom φ.hom.hom =
      zpowersHom (Multiplicative ℤ) (.ofAdd (multiplicativeGroupEquiv φ).fst) :=
  MonoidHom.ext_mint (by simp [ofAdd_multiplicativeGroupEquiv_fst])

/-- The character of an L-homomorphism takes the units of the values of the cocycle. -/
@[simp]
theorem multiplicativeGroupEquiv_snd_apply
    (φ : LHom (1 : W →* Aut 𝒪(𝔾ₘ,E)) (1 : W →* Aut 𝒪(𝔾ₘ,E))) (w : W) :
    (multiplicativeGroupEquiv φ).snd w = unitsContinuousMulEquiv E E (φ.cocycle w) := by
  rw [multiplicativeGroupEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    characterCocycleEquiv_apply, coe_equivMapDomain_snd]

/-- The homomorphism of groups in the L-homomorphism of `(n, χ)` is multiplication by `n` on the
character group. -/
@[simp]
theorem multiplicativeGroupEquiv_symm_hom (p : ℤ × (W →ₜ* Eˣ)) :
    (multiplicativeGroupEquiv.symm p).hom = _root_.CommHopfAlgCat.ofHom
      (MonoidAlgebra.mapDomainBialgHom E (zpowersHom (Multiplicative ℤ) (.ofAdd p.fst))) := by
  have h := mapDomainOfBialgHom_eq_zpowersHom_multiplicativeGroupEquiv_fst
    (multiplicativeGroupEquiv.symm p)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, MonoidAlgebra.mapDomainBialgHom_mapDomainOfBialgHom, _root_.CommHopfAlgCat.ofHom_hom]

/-- The cocycle in the L-homomorphism of `(n, χ)` takes the points of the values of `χ`. -/
@[simp]
theorem multiplicativeGroupEquiv_symm_cocycle_apply (p : ℤ × (W →ₜ* Eˣ)) (w : W) :
    (multiplicativeGroupEquiv.symm p).cocycle w = (unitsContinuousMulEquiv E E).symm (p.snd w) := by
  rw [ContinuousMulEquiv.eq_symm_apply, ← multiplicativeGroupEquiv_snd_apply,
    Equiv.apply_symm_apply]

/-- **The point homomorphism of the L-homomorphism `(n, χ)`** takes `(z, w)` to
`(z ^ n * χ w, w)`. -/
theorem unitsContinuousMulEquiv_pointHom_left
    (φ : LHom (1 : W →* Aut 𝒪(𝔾ₘ,E)) (1 : W →* Aut 𝒪(𝔾ₘ,E)))
    (x : LGroup (1 : W →* Aut 𝒪(𝔾ₘ,E)) E) :
    unitsContinuousMulEquiv E E (φ.pointHom x).left =
      unitsContinuousMulEquiv E E x.left ^ (multiplicativeGroupEquiv φ).fst *
        (multiplicativeGroupEquiv φ).snd x.right := by
  rw [multiplicativeGroupEquiv_snd_apply, unitsContinuousMulEquiv_apply,
    pointsMulEquiv_pointHom_left, _root_.mul_apply, MonoidHom.comp_apply,
    ← ofAdd_multiplicativeGroupEquiv_fst, unitsContinuousMulEquiv_apply,
    unitsContinuousMulEquiv_apply, ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

/-- The identity is the pair `(1, 1)`. -/
@[simp]
theorem multiplicativeGroupEquiv_id :
    multiplicativeGroupEquiv (LHom.id (1 : W →* Aut 𝒪(𝔾ₘ,E))) = (1, 1) :=
  Prod.ext (Multiplicative.ofAdd.injective (by simp [ofAdd_multiplicativeGroupEquiv_fst]))
    (ContinuousMonoidHom.ext fun _ ↦ by simp)

/-- **The composite `(n', χ') ∘ (n, χ)`** is `(n' * n, χ ^ n' * χ')`. -/
@[simp]
theorem multiplicativeGroupEquiv_comp
    (ψ φ : LHom (1 : W →* Aut 𝒪(𝔾ₘ,E)) (1 : W →* Aut 𝒪(𝔾ₘ,E))) :
    multiplicativeGroupEquiv (ψ.comp φ) =
      ((multiplicativeGroupEquiv ψ).fst * (multiplicativeGroupEquiv φ).fst,
        (multiplicativeGroupEquiv φ).snd ^ (multiplicativeGroupEquiv ψ).fst *
          (multiplicativeGroupEquiv ψ).snd) := by
  refine Prod.ext (Multiplicative.ofAdd.injective ?_) (ContinuousMonoidHom.ext fun w ↦ ?_)
  · rw [ofAdd_multiplicativeGroupEquiv_fst]
    simp [mapDomainOfBialgHom_eq_zpowersHom_multiplicativeGroupEquiv_fst, ← ofAdd_zsmul]
  · -- The value of the cocycle is the first component of the point homomorphism of `ψ`.
    rw [multiplicativeGroupEquiv_snd_apply, comp_cocycle_apply,
      ← pointHom_left ψ ⟨φ.cocycle w, w⟩, unitsContinuousMulEquiv_pointHom_left,
      ← multiplicativeGroupEquiv_snd_apply, _root_.mul_apply, ContinuousMonoidHom.zpow_apply]

end PowerMap

end TauCeti.Langlands.LHom
