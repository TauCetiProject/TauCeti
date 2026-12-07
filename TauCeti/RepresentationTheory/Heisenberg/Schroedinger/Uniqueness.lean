/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.CharacterReflexive
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.IntegralDomain
import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Induced
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Uniqueness of the smooth Schrödinger model

Let `B : X × Y → R` be a pairing, `ψ` a locally constant character of `R` with values in a field
`k` of characteristic zero, and `H(W)` the Heisenberg group of the polarization `W = X × Y`, in
the half-form convention, with its product topology. This file proves the **smooth Stone–von
Neumann theorem** in a form that only uses Pontryagin duality for compact open subgroups: every
irreducible smooth representation `ρ` of `H(W)` on which each central element `(t, 0)` acts by
`ψ t` is isomorphic to the Schrödinger representation on the space `S(X)` of locally constant
compactly supported functions (`LinearMap.schroedingerCompactlySupported`), and its intertwining
endomorphisms are scalars.

The duality input is a supply of compact open subgroups `L ≤ X` that are *character-reflexive*
(`AddSubgroup.IsCharacterReflexive`): the annihilator `L^⊥ ≤ Y` of `L` under `ψ ∘ B` is compact
open and `L` is the annihilator of `L^⊥`. The hypothesis
`LinearMap.HasCharacterReflexiveSubgroups` asks for such `L` inside every neighbourhood of `0`
in `X`, with `L^⊥` inside every neighbourhood of `0` in `Y`, and with `L^⊥` containing any
compact subset of `Y`. For a nondegenerate bilinear form on a finite-dimensional space `V` over a
nonarchimedean local field, lattices and their dual lattices provide them
(`LinearMap.BilinForm.Nondegenerate.hasCharacterReflexiveSubgroups`), which gives the theorem for
the Heisenberg group of `V × V`.

Write `σ(x) = ρ(0, (x, 0))` and `τ(y) = ρ(0, (0, y))`, so that `σ(x) τ(y) = ψ(B x y) τ(y) σ(x)`.
The proof realizes `ρ` in the induced model, in the spirit of Mœglin–Vignéras–Waldspurger:

* A nonzero vector fixed by `σ(L)` and `τ(L^⊥)` exists. Any `v ≠ 0` is fixed by `σ(L₁)` and
  `τ(L^⊥)` for character-reflexive `L` and `L₁`, and the finite Fourier inversion
  `∑_{b ∈ L₁^⊥ / L^⊥} τ(b)⁻¹ ∑_{a ∈ L / L₁} σ(a) τ(b) v = [L₁^⊥ : L^⊥] v` shows that one of the
  inner sums is nonzero; each inner sum is fixed by `σ(L)` and `τ(L^⊥)`.
* Such a vector `w` does not lie in the span of the vectors `τ(y) ξ - ξ`: otherwise averaging
  over a large compact open subgroup of `Y` would kill it, contradicting the same inversion with
  the roles of `X` and `Y` exchanged. So some linear form `f` with `f ∘ τ(y) = f` has `f w ≠ 0`.
* `ξ ↦ (u ↦ f (σ(u) ξ))` is a nonzero intertwining map to the Schrödinger representation on
  functions `X → k`; smoothness makes its values locally constant, and invariance under
  `τ(L^⊥)` makes them supported in `L`. Irreducibility on both sides
  (`LinearMap.subrepresentation_schroedingerCompactlySupported_eq_bot_or_eq_top`) makes it an
  isomorphism.
* The same map sends every vector fixed by `σ(L)` and `τ(L^⊥)` to a multiple of the indicator
  of `L`, so such vectors form a line, and an intertwining endomorphism is a scalar on it, hence
  everywhere. No algebraic closedness or countability is needed for this Schur lemma.

## Main results

* `LinearMap.nonempty_equiv_schroedingerCompactlySupported`: with enough character-reflexive
  subgroups, an irreducible smooth representation with central character `ψ` is isomorphic to the
  Schrödinger model on `S(X)`.
* `LinearMap.exists_toLinearMap_eq_smul_id_of_isIrreducible`: its intertwining endomorphisms are
  scalars.
* `LinearMap.BilinForm.Nondegenerate.nonempty_equiv_schroedingerCompactlySupported`,
  `LinearMap.BilinForm.Nondegenerate.exists_toLinearMap_eq_smul_id_of_isIrreducible`: the same
  for a nondegenerate bilinear form over a nonarchimedean local field and a nontrivial locally
  constant character.

## References

* C. Mœglin, M.-F. Vignéras and J.-L. Waldspurger, *Correspondances de Howe sur un corps
  p-adique*, Lecture Notes in Math. 1291, Springer, 1987, Chapitre 2, I.2.
* S. Kudla, *Notes on the local theta correspondence* (1996), I.1, Theorem 1.1, and I.2.
-/

public section

noncomputable section

open Multiplicative TauCeti Set Function Topology Representation

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

/-! ### Finite Fourier inversion for operators commuting up to a bicharacter -/

section Fourier

variable {k E P Q : Type*} [Field k] [AddCommGroup E] [Module k E] [CommGroup P] [CommGroup Q]
  {σ : Representation k P E} {τ : Representation k Q E} {c : P → Q →* k}
  {KP NP : Subgroup P} {KQ NQ : Subgroup Q}
  [Fintype (KP ⧸ NP.subgroupOf KP)] [Fintype (KQ ⧸ NQ.subgroupOf KQ)]

omit [CommGroup P] in
/-- The character sum `∑_{b ∈ K_Q / N_Q} χ b` of a character `χ` of `Q` trivial on `N_Q` is
`[K_Q : N_Q]` when `χ` is trivial on `K_Q`, and `0` otherwise. -/
private theorem sum_out_eq {χ : Q →* k} (h₂ : ∀ q ∈ NQ, χ q = 1)
    [Decidable (∀ q ∈ KQ, χ q = 1)] :
    ∑ b : KQ ⧸ NQ.subgroupOf KQ, χ (b.out : Q) =
      if ∀ q ∈ KQ, χ q = 1 then (Fintype.card (KQ ⧸ NQ.subgroupOf KQ) : k) else 0 := by
  let χ' : KQ ⧸ NQ.subgroupOf KQ →* k :=
    QuotientGroup.lift _ (χ.comp KQ.subtype) fun q hq ↦ h₂ q (Subgroup.mem_subgroupOf.1 hq)
  have hχ' (b : KQ ⧸ NQ.subgroupOf KQ) : χ' b = χ (b.out : Q) := by
    conv_lhs => rw [← QuotientGroup.out_eq' b]
    rfl
  simp_rw [← hχ']
  split_ifs with hp
  · have h1 (b : KQ ⧸ NQ.subgroupOf KQ) : χ' b = 1 := by rw [hχ']; exact hp _ b.out.property
    simp [h1]
  · refine sum_hom_units_eq_zero χ' fun hχ1 ↦ hp fun q hq ↦ ?_
    exact (QuotientGroup.lift_mk _ _ (⟨q, hq⟩ : KQ)).symm.trans (DFunLike.congr_fun hχ1 _)

/-- **Finite Fourier inversion.** Let `σ` and `τ` be representations of commutative groups `P` and
`Q` on the same space with `σ(p) τ(q) = c (p, q) τ(q) σ(p)`. Let `N_P ≤ K_P` and `N_Q ≤ K_Q` be
pairs of subgroups of finite index for which `c` is trivial on `N_P × K_Q` and on `K_P × N_Q`, and
such that `N_P` is the subgroup of `K_P` orthogonal to `K_Q`. For `v` fixed by `σ(N_P)`,
`∑_{b ∈ K_Q / N_Q} τ(b)⁻¹ ∑_{a ∈ K_P / N_P} σ(a) τ(b) v = [K_Q : N_Q] v`. -/
private theorem sum_inv_relNorm_apply
    (hc : ∀ p q (ξ : E), σ p (τ q ξ) = c p q • τ q (σ p ξ))
    (h₁ : ∀ p ∈ NP, ∀ q ∈ KQ, c p q = 1) (h₂ : ∀ p ∈ KP, ∀ q ∈ NQ, c p q = 1)
    (h₃ : ∀ p ∈ KP, (∀ q ∈ KQ, c p q = 1) → p ∈ NP) {v : E} (hv : ∀ p ∈ NP, σ p v = v) :
    ∑ b : KQ ⧸ NQ.subgroupOf KQ,
        τ (b.out : Q)⁻¹ (relNorm (σ.comp KP.subtype) (NP.subgroupOf KP) (τ (b.out : Q) v)) =
      Fintype.card (KQ ⧸ NQ.subgroupOf KQ) • v := by
  classical
  have hconj (p : P) (q : Q) : τ q⁻¹ (σ p (τ q v)) = c p q • σ p v := by
    rw [hc, map_smul, inv_self_apply]
  -- The trivial coset is the only one whose representative is orthogonal to `K_Q`.
  have hone (a : KP ⧸ NP.subgroupOf KP) : (∀ q ∈ KQ, c (a.out : P) q = 1) ↔ a = 1 := by
    conv_rhs => rw [← QuotientGroup.out_eq' a]
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨h₃ _ a.out.property, fun h q hq ↦ h₁ _ h q hq⟩
  simp_rw [relNorm_apply, map_sum, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    hconj]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_out_eq (h₂ _ (Subtype.prop _)), hone, ite_smul, zero_smul,
    Finset.sum_ite_eq' Finset.univ (1 : KP ⧸ NP.subgroupOf KP), Finset.mem_univ, ite_true,
    Nat.cast_smul_eq_nsmul]
  rw [hv _ (h₃ _ (Subtype.prop _) ((hone 1).2 rfl))]

end Fourier

/-! ### Position and modulation elements of the Heisenberg group -/

section Heisenberg

variable {R X Y k E : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Field k] [AddCommGroup E] [Module k E]
  {B : X →ₗ[R] Y →ₗ[R] R} {ψ : AddChar R k}

variable (B) in
/-- The position elements `x ↦ (0, (x, 0))` of the Heisenberg group. -/
private def positionHom :
    Multiplicative X →*
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension where
  toFun x := ⟨1, ofAdd (x.toAdd, 0)⟩
  map_one' := rfl
  map_mul' x x' := by
    rw [halfForm_mul_eq]
    refine FactorSet.Extension.ext ?_ ?_ <;> simp

variable (B) in
/-- The modulation elements `y ↦ (0, (0, y))` of the Heisenberg group, the restriction of
`LinearMap.heisenbergLagrangianHom` to `Y`. -/
private def modulationHom :
    Multiplicative Y →*
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension :=
  B.heisenbergLagrangianHom.comp (AddMonoidHom.inr R Y).toMultiplicative

private theorem positionHom_apply (x : Multiplicative X) :
    positionHom B x = ⟨1, ofAdd (x.toAdd, 0)⟩ :=
  (rfl)

private theorem modulationHom_apply (y : Multiplicative Y) :
    modulationHom B y = ⟨1, ofAdd (0, y.toAdd)⟩ := by
  rw [modulationHom, MonoidHom.comp_apply, heisenbergLagrangianHom_apply]
  simp

/-- `(0, (u, 0)) (t, (x, y)) = (t + B u y + ½ B x y, 0) (0, (0, y)) (0, (u + x, 0))`. -/
private theorem positionHom_mul_eq (u : X)
    (p : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    positionHom B (ofAdd u) * p =
      FactorSet.inl _ (ofAdd (p.left.toAdd + B u p.right.toAdd.2 +
          ⅟(2 : R) • B p.right.toAdd.1 p.right.toAdd.2)) *
        (modulationHom B (ofAdd p.right.toAdd.2) *
          positionHom B (ofAdd (u + p.right.toAdd.1))) := by
  refine FactorSet.Extension.ext (toAdd.injective ?_) ?_
  · simp only [FactorSet.Extension.mul_left, FactorSet.inl_left, FactorSet.inl_right,
      FactorSet.Extension.mul_right, positionHom_apply, modulationHom_apply,
      trivialMulDistribMulAction_smul, FactorSet.map_one_fst, mul_one, one_mul,
      BilinMap.bilinearFactorSet_apply, toAdd_mul, toAdd_ofAdd, LinearMap.smul_apply,
      LinearMap.sub_apply, polarizedForm_apply, flip_apply, map_zero, map_add,
      LinearMap.add_apply, smul_eq_mul]
    linear_combination (B u p.right.toAdd.2) * (invOf_two_add_invOf_two : (⅟2 : R) + ⅟2 = 1)
  · refine toAdd.injective (Prod.ext ?_ ?_) <;>
      simp [positionHom_apply, modulationHom_apply]

variable {ρ : Representation k
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E}

/-- The action of a position element on `ρ p ξ`, read off from `LinearMap.positionHom_mul_eq`. -/
private theorem apply_positionHom_apply
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) (u : X)
    (p : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (ξ : E) :
    ρ (positionHom B (ofAdd u)) (ρ p ξ) =
      ψ (p.left.toAdd + B u p.right.toAdd.2 + ⅟(2 : R) • B p.right.toAdd.1 p.right.toAdd.2) •
        ρ (modulationHom B (ofAdd p.right.toAdd.2))
          (ρ (positionHom B (ofAdd (u + p.right.toAdd.1))) ξ) := by
  rw [← mul_apply_eq_comp, ← map_mul, positionHom_mul_eq, map_mul, mul_apply_eq_comp, hρ,
    map_mul, mul_apply_eq_comp]

/-- **The Heisenberg commutation relation** `σ(x) τ(y) = ψ(B x y) τ(y) σ(x)`. -/
private theorem apply_positionHom_modulationHom
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) (x : X) (y : Y)
    (ξ : E) :
    ρ (positionHom B (ofAdd x)) (ρ (modulationHom B (ofAdd y)) ξ) =
      ψ (B x y) • ρ (modulationHom B (ofAdd y)) (ρ (positionHom B (ofAdd x)) ξ) := by
  simpa [modulationHom_apply] using apply_positionHom_apply hρ x (modulationHom B (ofAdd y)) ξ

/-- The commutation relation in the order `τ(y) σ(x) = ψ(B (-x) y) σ(x) τ(y)`. -/
private theorem apply_modulationHom_positionHom
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) (x : X) (y : Y)
    (ξ : E) :
    ρ (modulationHom B (ofAdd y)) (ρ (positionHom B (ofAdd x)) ξ) =
      ψ (B (-x) y) • ρ (positionHom B (ofAdd x)) (ρ (modulationHom B (ofAdd y)) ξ) := by
  have h := congrArg (ρ (positionHom B (ofAdd x)))
    (apply_positionHom_modulationHom hρ (-x) y (ρ (positionHom B (ofAdd x)) ξ))
  rwa [ofAdd_neg, map_inv, inv_self_apply, self_inv_apply, map_smul] at h

end Heisenberg

/-! ### Vectors fixed by a character-reflexive pair -/

section Fixed

variable {R X Y k E : Type*} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Field k] [AddCommGroup E] [Module k E]
  {B : X →ₗ[R] Y →ₗ[R] R} {ψ : AddChar R k}

variable (B ψ) in
/-- The character `y ↦ ψ (B x y)` of `Y`, written multiplicatively. -/
private def pairingChar (x : Multiplicative X) : Multiplicative Y →* k :=
  (ψ.compAddMonoidHom (B x.toAdd).toAddMonoidHom).toMonoidHom

variable (B ψ) in
/-- The character `x ↦ ψ (B (-x) y)` of `X`, written multiplicatively. -/
private def pairingCharNeg (y : Multiplicative Y) : Multiplicative X →* k :=
  (ψ.compAddMonoidHom ((B.flip y.toAdd).toAddMonoidHom.comp (negAddMonoidHom))).toMonoidHom

private theorem pairingChar_apply (x : Multiplicative X) (y : Multiplicative Y) :
    pairingChar B ψ x y = ψ (B x.toAdd y.toAdd) :=
  (rfl)

private theorem pairingCharNeg_apply (y : Multiplicative Y) (x : Multiplicative X) :
    pairingCharNeg B ψ y x = ψ (B (-x.toAdd) y.toAdd) :=
  (rfl)

variable [Invertible (2 : R)]
  {ρ : Representation k
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E}

/-- Summing `σ(a) u` over `a ∈ L / L₁`, for `u` fixed by `σ(L₁)` and `τ(L^⊥)`, gives a vector fixed
by `σ(L)` and `τ(L^⊥)`. -/
private theorem relNorm_apply_mem_fixed
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) {L L₁ : AddSubgroup X}
    [Fintype (AddSubgroup.toSubgroup L ⧸
      (AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L))] {u : E}
    (hu₁ : ∀ x ∈ L₁, ρ (positionHom B (ofAdd x)) u = u)
    (huM : ∀ y ∈ L.characterAnnihilator ψ B, ρ (modulationHom B (ofAdd y)) u = u) :
    (∀ x ∈ L, ρ (positionHom B (ofAdd x))
      (relNorm ((ρ.comp (positionHom B)).comp (AddSubgroup.toSubgroup L).subtype)
        ((AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L)) u) =
      relNorm ((ρ.comp (positionHom B)).comp (AddSubgroup.toSubgroup L).subtype)
        ((AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L)) u) ∧
    ∀ y ∈ L.characterAnnihilator ψ B, ρ (modulationHom B (ofAdd y))
      (relNorm ((ρ.comp (positionHom B)).comp (AddSubgroup.toSubgroup L).subtype)
        ((AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L)) u) =
      relNorm ((ρ.comp (positionHom B)).comp (AddSubgroup.toSubgroup L).subtype)
        ((AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L)) u := by
  refine ⟨fun x hx ↦ relNorm_apply_eq_self
    (ρ := (ρ.comp (positionHom B)).comp (AddSubgroup.toSubgroup L).subtype)
    (H := (AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L))
    (fun h ↦ hu₁ _ ((Multiplicative.mem_toSubgroup _ _).1 (Subgroup.mem_subgroupOf.1 h.property)))
    ⟨ofAdd x, (Multiplicative.mem_toSubgroup _ _).2 hx⟩, fun y hy ↦ ?_⟩
  -- `τ(y)` commutes with `σ(L)`, as `y ∈ L^⊥`, and fixes `u`.
  rw [relNorm_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hc := apply_modulationHom_positionHom hρ (a.out : Multiplicative X).toAdd y u
  simp only [ofAdd_toAdd] at hc
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
  rw [hc, AddSubgroup.mem_characterAnnihilator.1 hy _
    (L.neg_mem ((Multiplicative.mem_toSubgroup _ _).1 a.out.property)), one_smul, huM y hy]

/-- The finite Fourier inversion for `σ` over `L / L₁` and `τ` over `L₁^⊥ / L^⊥`: for `v ≠ 0`
fixed by `σ(L₁)`, some sum `∑_{a ∈ L / L₁} σ(a) τ(b) v` with `b ∈ L₁^⊥` is nonzero. -/
private theorem exists_relNorm_apply_ne_zero [CharZero k]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) {L L₁ : AddSubgroup X}
    (hL₁ : (L₁.characterAnnihilator ψ B).characterAnnihilator ψ B.flip = L₁)
    [Fintype (AddSubgroup.toSubgroup L ⧸
      (AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L))]
    [Finite (AddSubgroup.toSubgroup (L₁.characterAnnihilator ψ B) ⧸
      (AddSubgroup.toSubgroup (L.characterAnnihilator ψ B)).subgroupOf
        (AddSubgroup.toSubgroup (L₁.characterAnnihilator ψ B)))]
    {v : E} (hv : v ≠ 0) (hv₁ : ∀ x ∈ L₁, ρ (positionHom B (ofAdd x)) v = v) :
    ∃ b ∈ L₁.characterAnnihilator ψ B,
      relNorm ((ρ.comp (positionHom B)).comp (AddSubgroup.toSubgroup L).subtype)
        ((AddSubgroup.toSubgroup L₁).subgroupOf (AddSubgroup.toSubgroup L))
          (ρ (modulationHom B (ofAdd b)) v) ≠ 0 := by
  let := Fintype.ofFinite (AddSubgroup.toSubgroup (L₁.characterAnnihilator ψ B) ⧸
    (AddSubgroup.toSubgroup (L.characterAnnihilator ψ B)).subgroupOf
      (AddSubgroup.toSubgroup (L₁.characterAnnihilator ψ B)))
  have key := sum_inv_relNorm_apply (σ := ρ.comp (positionHom B))
    (τ := ρ.comp (modulationHom B)) (c := pairingChar B ψ) (KP := AddSubgroup.toSubgroup L)
    (NP := AddSubgroup.toSubgroup L₁)
    (KQ := AddSubgroup.toSubgroup (L₁.characterAnnihilator ψ B))
    (NQ := AddSubgroup.toSubgroup (L.characterAnnihilator ψ B))
    (fun x y ξ ↦ apply_positionHom_modulationHom hρ x.toAdd y.toAdd ξ)
    (fun x hx y hy ↦ AddSubgroup.mem_characterAnnihilator.1
      ((Multiplicative.mem_toSubgroup _ _).1 hy) _ ((Multiplicative.mem_toSubgroup _ _).1 hx))
    (fun x hx y hy ↦ AddSubgroup.mem_characterAnnihilator.1
      ((Multiplicative.mem_toSubgroup _ _).1 hy) _ ((Multiplicative.mem_toSubgroup _ _).1 hx))
    (fun x _ hx ↦ (Multiplicative.mem_toSubgroup _ _).2 <| by
      rw [← hL₁]
      exact AddSubgroup.mem_characterAnnihilator.2 fun y hy ↦
        hx (ofAdd y) ((Multiplicative.mem_toSubgroup _ _).2 hy))
    (fun x hx ↦ hv₁ _ ((Multiplicative.mem_toSubgroup _ _).1 hx))
  have hne := key ▸ (Nat.cast_smul_eq_nsmul k _ v) ▸
    smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hv
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨_, (Multiplicative.mem_toSubgroup _ _).1 b.out.property, fun h ↦ hb ?_⟩
  simp only [ofAdd_toAdd] at h
  simp only [MonoidHom.comp_apply, h, map_zero]

variable [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y]

variable (B) in
private theorem continuous_positionHom : Continuous (positionHom B) :=
  FactorSet.Extension.isInducing_leftRight.continuous_iff.2 <|
    continuous_const.prodMk (continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const))

variable (B) in
private theorem continuous_modulationHom : Continuous (modulationHom B) := by
  rw [show ⇑(modulationHom B) = _ from funext modulationHom_apply]
  exact FactorSet.Extension.isInducing_leftRight.continuous_iff.2 <|
    continuous_const.prodMk (continuous_ofAdd.comp (continuous_const.prodMk continuous_toAdd))

/-- A smooth vector is fixed by the position elements of a neighbourhood of `0`. -/
private theorem setOf_apply_positionHom_eq_mem_nhds [ρ.IsSmooth] (ξ : E) :
    {x : X | ρ (positionHom B (ofAdd x)) ξ = ξ} ∈ 𝓝 0 :=
  ((IsSmooth.isOpen_stabilizer (ρ := ρ) ξ).preimage
    ((continuous_positionHom B).comp continuous_ofAdd)).mem_nhds (by simp)

/-- A smooth vector is fixed by the modulation elements of a neighbourhood of `0`. -/
private theorem setOf_apply_modulationHom_eq_mem_nhds [ρ.IsSmooth] (ξ : E) :
    {y : Y | ρ (modulationHom B (ofAdd y)) ξ = ξ} ∈ 𝓝 0 :=
  ((IsSmooth.isOpen_stabilizer (ρ := ρ) ξ).preimage
    ((continuous_modulationHom B).comp continuous_ofAdd)).mem_nhds (by simp)

/-- A compact subgroup has finite index over its intersection with an open subgroup. -/
private theorem finite_quotient_subgroupOf {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {K N : AddSubgroup A} (hK : IsCompact (K : Set A))
    (hN : IsOpen (N : Set A)) :
    Finite (AddSubgroup.toSubgroup K ⧸ (AddSubgroup.toSubgroup N).subgroupOf
      (AddSubgroup.toSubgroup K)) := by
  have : CompactSpace (AddSubgroup.toSubgroup K) :=
    (isCompact_iff_compactSpace (s := (AddSubgroup.toSubgroup K : Set (Multiplicative A)))).1 hK
  exact Subgroup.quotient_finite_of_isOpen (G := AddSubgroup.toSubgroup K) _
    (hN.preimage continuous_subtypeVal)

/-- For a smooth representation `τ` of `Y` and a vector `w` fixed by an open subgroup `N`, if `w`
lies in the span of the `τ(y) ξ - ξ` with `y` in a compact subgroup `K`, then the sum of the
`τ(b) w` over `b ∈ K / N` vanishes: it is a multiple of the average of `w` over `K`. -/
private theorem relNorm_apply_eq_zero_of_mem_coinvariantsKer [CharZero k]
    {τ : Representation k (Multiplicative Y) E} [τ.IsSmooth] [IsTopologicalAddGroup Y]
    {K N : AddSubgroup Y} (hK : IsCompact (K : Set Y)) (hN : IsOpen (N : Set Y))
    [Fintype (AddSubgroup.toSubgroup K ⧸
      (AddSubgroup.toSubgroup N).subgroupOf (AddSubgroup.toSubgroup K))]
    {w : E} (hwN : ∀ y ∈ N, τ (ofAdd y) w = w)
    (hw : w ∈ Coinvariants.ker (τ.comp (AddSubgroup.toSubgroup K).subtype)) :
    relNorm (τ.comp (AddSubgroup.toSubgroup K).subtype)
      ((AddSubgroup.toSubgroup N).subgroupOf (AddSubgroup.toSubgroup K)) w = 0 := by
  have : CompactSpace (AddSubgroup.toSubgroup K) :=
    (isCompact_iff_compactSpace (s := (AddSubgroup.toSubgroup K : Set (Multiplicative Y)))).1 hK
  have hU : HasUnitProOrder k (AddSubgroup.toSubgroup K) := hasUnitProOrder_of_algebra k
  have h := smoothAverage_apply_eq_relNorm (τ.comp (AddSubgroup.toSubgroup K).subtype) hU
    (hN.preimage continuous_subtypeVal) (v := w) fun h hh ↦ mem_stabilizer.2 <|
      hwN _ ((Multiplicative.mem_toSubgroup _ _).1 (Subgroup.mem_subgroupOf.1 hh))
  rw [show smoothAverage _ hU w = 0 from LinearMap.mem_ker.1 (by rwa [ker_smoothAverage])] at h
  have hunit : IsUnit (Ring.inverse (((AddSubgroup.toSubgroup N).subgroupOf
      (AddSubgroup.toSubgroup K)).index : k)) :=
    (Ne.isUnit (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)).ringInverse
  exact hunit.smul_eq_zero.1 h.symm

omit [Invertible (2 : R)] [TopologicalSpace R] in
/-- A vector in the span of the `τ(y) ξ - ξ` lies in the span of those with `y` in the
annihilator of some character-reflexive `L₂`: only finitely many `y` are involved. -/
private theorem exists_mem_coinvariantsKer_comp {τ : Representation k (Multiplicative Y) E}
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) {w : E} (hw : w ∈ Coinvariants.ker τ) :
    ∃ L₂ : AddSubgroup X, L₂.IsCharacterReflexive ψ B ∧
      w ∈ Coinvariants.ker
        (τ.comp (AddSubgroup.toSubgroup (L₂.characterAnnihilator ψ B)).subtype) := by
  classical
  obtain ⟨T, hT, hwT⟩ := Submodule.mem_span_finite_of_mem_span hw
  have hTg (t : E) (ht : t ∈ T) : ∃ g : Multiplicative Y, ∃ ξ : E, τ g ξ - ξ = t := by
    obtain ⟨⟨g, ξ⟩, h⟩ := hT ht
    exact ⟨g, ξ, h⟩
  choose! g ξ hgξ using hTg
  obtain ⟨L₂, hL₂, hTL₂⟩ := hrefl.exists_subset_characterAnnihilator_of_isCompact
    (T.finite_toSet.image fun t ↦ (g t).toAdd).isCompact
  refine ⟨L₂, hL₂, Submodule.span_le.2 (fun t ht ↦ ?_) hwT⟩
  rw [SetLike.mem_coe, ← hgξ t ht]
  exact Coinvariants.sub_mem_ker
    (⟨g t, (Multiplicative.mem_toSubgroup _ _).2 (hTL₂ ⟨t, ht, rfl⟩)⟩ :
      AddSubgroup.toSubgroup (L₂.characterAnnihilator ψ B)) (ξ t)

variable [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]

/-- **Step one.** A nonzero smooth representation with central character `ψ` has a nonzero vector
fixed by `σ(L)` and `τ(L^⊥)` for some character-reflexive `L`. -/
private theorem exists_ne_zero_forall_apply_eq [CharZero k] [ρ.IsSmooth] [Nontrivial E]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) :
    ∃ L : AddSubgroup X, L.IsCharacterReflexive ψ B ∧ ∃ w : E, w ≠ 0 ∧
      (∀ x ∈ L, ρ (positionHom B (ofAdd x)) w = w) ∧
      ∀ y ∈ L.characterAnnihilator ψ B, ρ (modulationHom B (ofAdd y)) w = w := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- `v` is fixed by `τ(L^⊥)` and by `σ(L₁)` for character-reflexive `L` and `L₁`.
  obtain ⟨L, hL, hLv⟩ := hrefl.exists_characterAnnihilator_subset_of_mem_nhds
    (setOf_apply_modulationHom_eq_mem_nhds (ρ := ρ) v)
  obtain ⟨L₁, hL₁, hL₁v⟩ :=
    hrefl.exists_subset_of_mem_nhds (setOf_apply_positionHom_eq_mem_nhds (ρ := ρ) v)
  let := @Fintype.ofFinite _ (finite_quotient_subgroupOf hL.isCompact hL₁.isOpen)
  have := finite_quotient_subgroupOf hL₁.isCompact_characterAnnihilator
    hL.isOpen_characterAnnihilator
  obtain ⟨b, hb, hbv⟩ := exists_relNorm_apply_ne_zero (L := L) hρ
    hL₁.characterAnnihilator_characterAnnihilator_flip hv fun x hx ↦ hL₁v hx
  -- `τ(b) v` is still fixed by `σ(L₁)`, as `b ∈ L₁^⊥`, and by `τ(L^⊥)`, as `Y` is commutative.
  refine ⟨L, hL, _, hbv, relNorm_apply_mem_fixed hρ (fun x hx ↦ ?_) fun y hy ↦ ?_⟩
  · rw [apply_positionHom_modulationHom hρ, AddSubgroup.mem_characterAnnihilator.1 hb x hx,
      one_smul, show ρ (positionHom B (ofAdd x)) v = v from hL₁v hx]
  · rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm (ofAdd y), map_mul, map_mul,
      mul_apply_eq_comp, show ρ (modulationHom B (ofAdd y)) v = v from hLv hy]

/-- **Step two.** A nonzero vector fixed by `σ(L)` and `τ(L^⊥)`, for a character-reflexive `L`,
is not in the span of the vectors `τ(y) ξ - ξ`: averaging over a compact open subgroup `L₂^⊥` of
`Y` containing the finitely many `y` involved would kill it, contradicting the finite Fourier
inversion for `τ` over `L₂^⊥ / L^⊥` and `σ` over `L / L₂`. -/
private theorem notMem_coinvariantsKer [CharZero k] [ρ.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) {L : AddSubgroup X}
    (hL : L.IsCharacterReflexive ψ B) {w : E} (hw : w ≠ 0)
    (hwL : ∀ x ∈ L, ρ (positionHom B (ofAdd x)) w = w)
    (hwM : ∀ y ∈ L.characterAnnihilator ψ B, ρ (modulationHom B (ofAdd y)) w = w) :
    w ∉ Coinvariants.ker (ρ.comp (modulationHom B)) := by
  intro hker
  have : IsSmooth (ρ.comp (modulationHom B)) := IsSmooth.comp (continuous_modulationHom B)
  obtain ⟨L₂, hL₂, hw₂⟩ := exists_mem_coinvariantsKer_comp hrefl hker
  let := @Fintype.ofFinite _ (finite_quotient_subgroupOf hL₂.isCompact_characterAnnihilator
    hL.isOpen_characterAnnihilator)
  let := @Fintype.ofFinite _ (finite_quotient_subgroupOf hL.isCompact hL₂.isOpen)
  have hrel := relNorm_apply_eq_zero_of_mem_coinvariantsKer hL₂.isCompact_characterAnnihilator
    hL.isOpen_characterAnnihilator hwM hw₂
  have key := sum_inv_relNorm_apply (σ := ρ.comp (modulationHom B))
    (τ := ρ.comp (positionHom B)) (c := pairingCharNeg B ψ)
    (KP := AddSubgroup.toSubgroup (L₂.characterAnnihilator ψ B))
    (NP := AddSubgroup.toSubgroup (L.characterAnnihilator ψ B))
    (KQ := AddSubgroup.toSubgroup L) (NQ := AddSubgroup.toSubgroup L₂)
    (fun y x ξ ↦ by
      simpa [pairingCharNeg_apply] using apply_modulationHom_positionHom hρ x.toAdd y.toAdd ξ)
    (fun y hy x hx ↦ AddSubgroup.mem_characterAnnihilator.1
      ((Multiplicative.mem_toSubgroup _ _).1 hy) _
        (L.neg_mem ((Multiplicative.mem_toSubgroup _ _).1 hx)))
    (fun y hy x hx ↦ AddSubgroup.mem_characterAnnihilator.1
      ((Multiplicative.mem_toSubgroup _ _).1 hy) _
        (L₂.neg_mem ((Multiplicative.mem_toSubgroup _ _).1 hx)))
    (fun y _ hy ↦ (Multiplicative.mem_toSubgroup _ _).2 <|
      AddSubgroup.mem_characterAnnihilator.2 fun u hu ↦ by
        simpa [pairingCharNeg_apply] using
          hy (ofAdd (-u)) ((Multiplicative.mem_toSubgroup _ _).2 (L.neg_mem hu)))
    (fun y hy ↦ hwM _ ((Multiplicative.mem_toSubgroup _ _).1 hy))
  -- Every `σ(a)` with `a ∈ L` fixes `w`, so the left side is `0`.
  rw [Finset.sum_eq_zero fun a _ ↦ by
    rw [show ρ.comp (positionHom B) (a.out : Multiplicative X) w = w from
      hwL _ ((Multiplicative.mem_toSubgroup _ _).1 a.out.property), hrel, map_zero],
    ← Nat.cast_smul_eq_nsmul k] at key
  exact hw ((smul_eq_zero.1 key.symm).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero))

/-- **Steps one and two.** A nonzero smooth representation with central character `ψ` has a
vector `w ≠ 0` fixed by `σ(L)` and `τ(L^⊥)`, for a character-reflexive `L`, and a linear form `f`
invariant under every `τ(y)` with `f w ≠ 0`. -/
private theorem exists_linearForm [CharZero k] [ρ.IsSmooth] [Nontrivial E]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) :
    ∃ L : AddSubgroup X, L.IsCharacterReflexive ψ B ∧ ∃ w : E,
      (∀ x ∈ L, ρ (positionHom B (ofAdd x)) w = w) ∧
      (∀ y ∈ L.characterAnnihilator ψ B, ρ (modulationHom B (ofAdd y)) w = w) ∧
      ∃ f : E →ₗ[k] k, f w ≠ 0 ∧ ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ := by
  obtain ⟨L, hL, w, hw, hwL, hwM⟩ := exists_ne_zero_forall_apply_eq hρ hrefl
  obtain ⟨f, hfw, hker⟩ :=
    Submodule.exists_le_ker_of_notMem (notMem_coinvariantsKer hρ hrefl hL hw hwL hwM)
  refine ⟨L, hL, w, hwL, hwM, f, hfw, fun y ξ ↦ sub_eq_zero.1 ?_⟩
  rw [← map_sub]
  exact hker (Coinvariants.sub_mem_ker (ρ := ρ.comp (modulationHom B)) (ofAdd y) ξ)

end Fixed

/-! ### The coefficient map to the Schrödinger model -/

section Coefficient

variable {R X Y k E : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Field k] [AddCommGroup E] [Module k E]
  {B : X →ₗ[R] Y →ₗ[R] R} {ψ : AddChar R k}
  {ρ : Representation k
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E}

/-- For a linear form `f` invariant under the modulations `τ(y)`, the map
`ξ ↦ (u ↦ f (σ(u) ξ))` intertwines `ρ` with the Schrödinger representation on `X → k`. -/
private def coeffMap (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (f : E →ₗ[k] k) (hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ) :
    IntertwiningMap ρ (B.schroedinger ψ k) where
  toFun ξ u := f (ρ (positionHom B (ofAdd u)) ξ)
  map_add' ξ ξ' := by ext u; simp
  map_smul' c ξ := by ext u; simp
  isIntertwining' p := by
    ext ξ u
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      schroedinger_apply]
    rw [apply_positionHom_apply hρ, map_smul, hf, smul_eq_mul, smul_eq_mul]

private theorem coeffMap_apply
    {hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ} {f : E →ₗ[k] k}
    {hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ} (ξ : E) (u : X) :
    coeffMap hρ f hf ξ u = f (ρ (positionHom B (ofAdd u)) ξ) :=
  (rfl)

private theorem coeffMap_apply_zero
    {hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ} {f : E →ₗ[k] k}
    {hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ} (ξ : E) :
    coeffMap hρ f hf ξ 0 = f ξ := by
  rw [coeffMap_apply, ofAdd_zero, map_one, map_one, one_apply_eq_self]

/-- For an irreducible `ρ`, the coefficient map of a linear form that is nonzero somewhere is
injective. -/
private theorem coeffMap_injective [ρ.IsIrreducible]
    {hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ} {f : E →ₗ[k] k}
    {hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ}
    {w : E} (hfw : f w ≠ 0) :
    Function.Injective (coeffMap hρ f hf) := by
  refine (IsIrreducible.injective_or_eq_zero _).resolve_right fun h ↦ hfw ?_
  rw [← coeffMap_apply_zero (hρ := hρ) (hf := hf), h]
  rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- If `ξ` is fixed by `τ(L^⊥)` for a character-reflexive `L`, its coefficients vanish off `L`. -/
private theorem coeffMap_apply_eq_zero_of_notMem
    {hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ} {f : E →ₗ[k] k}
    {hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ} {L : AddSubgroup X}
    (hL : L.IsCharacterReflexive ψ B) {ξ : E}
    (hξ : ∀ y ∈ L.characterAnnihilator ψ B, ρ (modulationHom B (ofAdd y)) ξ = ξ) {u : X}
    (hu : u ∉ L) : coeffMap hρ f hf ξ u = 0 := by
  by_contra h
  refine hu ?_
  rw [← hL.characterAnnihilator_characterAnnihilator_flip]
  refine AddSubgroup.mem_characterAnnihilator.2 fun y hy ↦ ?_
  -- `f (σ(u) ξ) = f (σ(u) τ(y) ξ) = ψ (B u y) f (σ(u) ξ)`.
  have heq : coeffMap hρ f hf ξ u = ψ (B u y) * coeffMap hρ f hf ξ u := by
    conv_lhs => rw [coeffMap_apply, ← hξ y hy, apply_positionHom_modulationHom hρ, map_smul, hf]
    rfl
  simpa using (mul_eq_right₀ h).1 heq.symm

variable [TopologicalSpace R] [IsTopologicalAddGroup X]

/-- For a smooth `ρ`, the coefficients `u ↦ f (σ(u) ξ)` are locally constant. -/
private theorem isLocallyConstant_coeffMap_apply [ρ.IsSmooth]
    {hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ} {f : E →ₗ[k] k}
    {hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ}
    (ξ : E) :
    IsLocallyConstant (coeffMap hρ f hf ξ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun u ↦ ?_
  have h := (continuous_sub_right u).tendsto u
  rw [sub_self] at h
  filter_upwards [h (setOf_apply_positionHom_eq_mem_nhds (ρ := ρ) ξ)] with z hz
  rw [coeffMap_apply, coeffMap_apply, ← add_sub_cancel u z, ofAdd_add, map_mul, map_mul,
    mul_apply_eq_comp, show ρ (positionHom B (ofAdd (z - u))) ξ = ξ from hz]

/-- For a smooth `ρ`, the coefficients `u ↦ f (σ(u) ξ)` have compact support. -/
private theorem hasCompactSupport_coeffMap_apply [ρ.IsSmooth]
    {hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ} {f : E →ₗ[k] k}
    {hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ}
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) (ξ : E) :
    HasCompactSupport (coeffMap hρ f hf ξ) := by
  obtain ⟨L, hL, hLξ⟩ := hrefl.exists_characterAnnihilator_subset_of_mem_nhds
    (setOf_apply_modulationHom_eq_mem_nhds (ρ := ρ) ξ)
  exact HasCompactSupport.intro' hL.isCompact (AddSubgroup.isClosed_of_isOpen L hL.isOpen)
    fun u hu ↦ coeffMap_apply_eq_zero_of_notMem hL (fun y hy ↦ hLξ hy) hu


/-- For a smooth `ρ`, the coefficient map takes values in `S(X)`. -/
private def coeffMapCompactlySupported [ρ.IsSmooth] (hψ : IsLocallyConstant ψ)
    (hB : ∀ y, Continuous fun u ↦ B u y) (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (f : E →ₗ[k] k) (hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ) :
    IntertwiningMap ρ (B.schroedingerCompactlySupported ψ k hψ hB) where
  toFun ξ := ⟨⟨coeffMap hρ f hf ξ, isLocallyConstant_coeffMap_apply (hρ := hρ) (hf := hf) ξ⟩,
    LocallyConstant.mem_compactlySupported.2
      (hasCompactSupport_coeffMap_apply (hρ := hρ) (hf := hf) hrefl ξ)⟩
  map_add' ξ ξ' := by
    apply LocallyConstant.compactlySupported.coeFn_injective
    funext u
    simp [coeffMap_apply]
  map_smul' c ξ := by
    apply LocallyConstant.compactlySupported.coeFn_injective
    funext u
    simp [coeffMap_apply]
  isIntertwining' p := by
    ext ξ : 1
    apply LocallyConstant.compactlySupported.coeFn_injective
    funext u
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      schroedingerCompactlySupported_apply, schroedinger_apply, LocallyConstant.coe_mk,
      coeffMap_apply]
    rw [apply_positionHom_apply hρ, map_smul, hf]

private theorem coe_coeffMapCompactlySupported_apply [ρ.IsSmooth] {hψ : IsLocallyConstant ψ}
    {hB : ∀ y, Continuous fun u ↦ B u y} {hrefl : B.HasCharacterReflexiveSubgroups ψ}
    {hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ} {f : E →ₗ[k] k}
    {hf : ∀ (y : Y) (ξ : E), f (ρ (modulationHom B (ofAdd y)) ξ) = f ξ} (ξ : E) :
    ⇑(coeffMapCompactlySupported hψ hB hrefl hρ f hf ξ : LocallyConstant X k) =
      coeffMap hρ f hf ξ := by
  rfl

end Coefficient

/-! ### Smooth Stone–von Neumann -/

section StoneVonNeumann

variable {R X Y k E : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Field k] [CharZero k] [AddCommGroup E] [Module k E]
  [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup X]
  [IsTopologicalAddGroup Y] {B : X →ₗ[R] Y →ₗ[R] R} {ψ : AddChar R k}

omit [Invertible (2 : R)] [CharZero k] [TopologicalSpace R] [IsTopologicalAddGroup X]
  [IsTopologicalAddGroup Y] in
/-- With enough character-reflexive subgroups in a T1 space `X`, the characters `u ↦ ψ (B u y)`
separate the points of `X`. -/
private theorem eq_zero_of_forall_apply_eq_one [T1Space X]
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) {u : X} (hu : ∀ y, ψ (B u y) = 1) : u = 0 := by
  by_contra h
  obtain ⟨L, hL, hLu⟩ := hrefl.exists_subset_of_mem_nhds (isOpen_compl_singleton.mem_nhds
    (Ne.symm h : (0 : X) ≠ u))
  refine hLu ?_ rfl
  rw [← hL.characterAnnihilator_characterAnnihilator_flip]
  exact AddSubgroup.mem_characterAnnihilator.2 fun y _ ↦ hu y

/-- **Smooth Stone–von Neumann theorem.** Let `B : X × Y → R` be a pairing with enough
character-reflexive subgroups for a locally constant character `ψ` with values in a field of
characteristic zero (`LinearMap.HasCharacterReflexiveSubgroups`), for instance a nondegenerate
bilinear form over a nonarchimedean local field and a nontrivial locally constant character
(`LinearMap.BilinForm.Nondegenerate.hasCharacterReflexiveSubgroups`). Every irreducible smooth
representation of the Heisenberg group of `X × Y` on which each central element `(t, 0)` acts by
`ψ t` is isomorphic to the Schrödinger representation on the locally constant compactly supported
functions `X → k`. -/
theorem nonempty_equiv_schroedingerCompactlySupported [T1Space X] (hψ : IsLocallyConstant ψ)
    (hB : ∀ y, Continuous fun u ↦ B u y) (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    Nonempty (ρ.Equiv (B.schroedingerCompactlySupported ψ k hψ hB)) := by
  have := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  obtain ⟨L, -, w, -, -, f, hfw, hf⟩ := exists_linearForm hρ hrefl
  let Φ := coeffMapCompactlySupported hψ hB hrefl hρ f hf
  have hΦ (ξ : E) : ⇑(Φ ξ : LocallyConstant X k) = coeffMap hρ f hf ξ :=
    coe_coeffMapCompactlySupported_apply ξ
  have hinj : Function.Injective Φ := fun ξ ξ' h ↦
    coeffMap_injective hfw (by rw [← hΦ, ← hΦ, h])
  have hrange : Φ.range = ⊤ := by
    refine (subrepresentation_schroedingerCompactlySupported_eq_bot_or_eq_top
      (fun u hu ↦ eq_zero_of_forall_apply_eq_one hrefl hu) Φ.range).resolve_left fun h ↦ ?_
    rw [← IntertwiningMap.eq_zero_iff_range_eq_bot] at h
    refine hfw ?_
    rw [← coeffMap_apply_zero (hρ := hρ) (hf := hf), ← hΦ, h]
    rfl
  exact ⟨Φ.ofBijective ⟨hinj, (Φ.surjective_iff_range_eq_top).2 hrange⟩⟩

/-- **Schur's lemma for the Heisenberg group.** Under the hypotheses of the smooth Stone–von
Neumann theorem (`LinearMap.nonempty_equiv_schroedingerCompactlySupported`), every intertwining
endomorphism of an irreducible smooth representation with central character `ψ` is a scalar. No
algebraic closedness of `k` and no countability of the group is needed: the vectors fixed by
`σ(L)` and `τ(L^⊥)` form a line. -/
theorem exists_toLinearMap_eq_smul_id_of_isIrreducible
    (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (T : IntertwiningMap ρ ρ) : ∃ c : k, T.toLinearMap = c • LinearMap.id := by
  classical
  have := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  obtain ⟨L, hL, w, hwL, hwM, f, hfw, hf⟩ := exists_linearForm hρ hrefl
  -- The coefficients of a vector fixed by `σ(L)` and `τ(L^⊥)` are `f ξ` on `L` and `0` off `L`.
  have hcoeff (ξ : E) (hξL : ∀ x ∈ L, ρ (positionHom B (ofAdd x)) ξ = ξ)
      (hξM : ∀ y ∈ L.characterAnnihilator ψ B, ρ (modulationHom B (ofAdd y)) ξ = ξ) (u : X) :
      coeffMap hρ f hf ξ u = if u ∈ L then f ξ else 0 := by
    split_ifs with hu
    · rw [coeffMap_apply, hξL u hu]
    · exact coeffMap_apply_eq_zero_of_notMem hL hξM hu
  set c := f (T w) / f w
  have hTw : T w = c • w := by
    refine coeffMap_injective (hρ := hρ) (hf := hf) hfw (funext fun u ↦ ?_)
    rw [map_smul, Pi.smul_apply, hcoeff _ (fun x hx ↦ by rw [← T.isIntertwining, hwL x hx])
      (fun y hy ↦ by rw [← T.isIntertwining, hwM y hy]), hcoeff _ hwL hwM, smul_eq_mul]
    split_ifs
    · exact (div_mul_cancel₀ _ hfw).symm
    · rw [mul_zero]
  refine ⟨c, ?_⟩
  suffices h : T = c • IntertwiningMap.id ρ by rw [h]; rfl
  refine sub_eq_zero.1 <|
    (IsIrreducible.injective_or_eq_zero (T - c • IntertwiningMap.id ρ)).resolve_left fun h ↦ hfw ?_
  have h0 : (T - c • IntertwiningMap.id ρ) w = (T - c • IntertwiningMap.id ρ) 0 := by
    simp [hTw]
  rw [h h0, map_zero]

end StoneVonNeumann


/-! ### Nonarchimedean local fields -/

section LocalField

open ValuativeRel

variable {K V k E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [TopologicalSpace V] [ContinuousAdd V] [IsModuleTopology K V]
  [Field k] [CharZero k]
  [AddCommGroup E] [Module k E] {B : LinearMap.BilinForm K V} {ψ : AddChar K k}

/-- **Smooth Stone–von Neumann theorem over a nonarchimedean local field.** Let `B` be a
nondegenerate bilinear form on a finite-dimensional vector space `V` over a nonarchimedean local
field `K` with `2` invertible, and `ψ` a nontrivial locally constant character of `K` with values
in a field of characteristic zero. Every irreducible smooth representation of the Heisenberg group
of the polarization `V × V` on which each central element `(t, 0)` acts by `ψ t` is isomorphic to
the Schrödinger representation on the locally constant compactly supported functions `V → k`. -/
theorem BilinForm.Nondegenerate.nonempty_equiv_schroedingerCompactlySupported
    (hB : B.Nondegenerate) (hψ : IsLocallyConstant ψ) (h1 : ψ ≠ 1)
    (ρ : Representation k
      (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : K) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    Nonempty (ρ.Equiv (B.schroedingerCompactlySupported ψ k hψ
      fun y ↦ IsModuleTopology.continuous_of_linearMap (B.flip y))) := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  have : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis K V)
  exact LinearMap.nonempty_equiv_schroedingerCompactlySupported hψ _
    (hB.hasCharacterReflexiveSubgroups ((hψ.isOpen_fiber 1).mem_nhds ψ.map_zero_eq_one) h1)
    ρ hρ

omit [ContinuousAdd V] in
/-- **Schur's lemma for the Heisenberg group over a nonarchimedean local field.** Under the
hypotheses of `LinearMap.BilinForm.Nondegenerate.nonempty_equiv_schroedingerCompactlySupported`,
every intertwining endomorphism of an irreducible smooth representation with central character
`ψ` is a scalar. -/
theorem BilinForm.Nondegenerate.exists_toLinearMap_eq_smul_id_of_isIrreducible
    (hB : B.Nondegenerate) (hψ : IsLocallyConstant ψ) (h1 : ψ ≠ 1)
    (ρ : Representation k
      (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : K) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (T : IntertwiningMap ρ ρ) : ∃ c : k, T.toLinearMap = c • LinearMap.id := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  exact LinearMap.exists_toLinearMap_eq_smul_id_of_isIrreducible
    (hB.hasCharacterReflexiveSubgroups ((hψ.isOpen_fiber 1).mem_nhds ψ.map_zero_eq_one) h1)
    ρ hρ T

end LocalField

end LinearMap
