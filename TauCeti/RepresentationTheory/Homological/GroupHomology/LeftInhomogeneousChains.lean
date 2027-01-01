/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.Data.Fin.Tuple.RevInv
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Inhomogeneous chains with the left-action differential

Mathlib computes group homology `Hₙ(G, A)` with the complex `groupHomology.inhomogeneousChains A`,
whose `n`-chains are `Gⁿ →₀ A` and whose differential lets the *first* bar entry act on the
coefficient through its *inverse*:
`d([g₁|…|gₙ] ⊗ a) = [g₂|…|gₙ] ⊗ g₁⁻¹a + ∑ⱼ (-1)ʲ [g₁|…|gⱼgⱼ₊₁|…|gₙ] ⊗ a + (-1)ⁿ [g₁|…|gₙ₋₁] ⊗ a`.

Many sources, notably Feng–Galatius–Venkatesh in their description of relative group homology,
use instead the left-action convention, in which the *last* bar entry acts on the coefficient:
`d([g₁|…|gₙ] ⊗ a) = [g₁|…|gₙ₋₁] ⊗ gₙa + ∑ⱼ (-1)ⁿ⁻ʲ [g₁|…|gⱼgⱼ₊₁|…|gₙ] ⊗ a + (-1)ⁿ [g₂|…|gₙ] ⊗ a`.
In degree one this is `d([g] ⊗ a) = ga - a`, and the vanishing of a functional `α` on the
boundaries of `2`-chains is the cocycle relation `α(gg', a) = α(g, g'a) + α(g', a)`
(`TauCeti.groupHomology.leftInhomogeneousChains.lsum_comp_d₂₁_eq_zero_iff`). This is the
relation satisfied by the cocycle `g • s(a) - s(g • a)` of an extension by a module with trivial
`G`-action, with a chosen section (`TauCeti.SectionedExtension.cocycle_mul`).

This file defines the left-action complex `TauCeti.groupHomology.leftInhomogeneousChains A` and
compares it with Mathlib's: reversing a bar and inverting its entries,
`[g₁|…|gₙ] ⊗ a ↦ [gₙ⁻¹|…|g₁⁻¹] ⊗ a`, is an involutive isomorphism of chain complexes
(`TauCeti.groupHomology.leftInhomogeneousChainsIso`, built from the tuple involution
`Fin.revInv`). It is natural in the group and the coefficients, and identifies the homology of
the left-action complex with Mathlib's `groupHomology A n`.

The chain complex of the category `SingleObj G` with coefficients in `A`, compared with Mathlib's
inhomogeneous chains in `TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.GroupHomology`,
also lets group elements act on the left, but indexes a bar by its composable string of arrows,
which lists the entries in the opposite order. This file instead keeps Mathlib's chain modules
`Gⁿ →₀ A` and their indexing, and changes only the differential, so that both conventions are
available on the same chains.

## Main definitions

* `TauCeti.groupHomology.leftInhomogeneousChains A`: the inhomogeneous chains of `A` with the
  left-action differential.
* `TauCeti.groupHomology.leftInhomogeneousChainsIso A`: its isomorphism with
  `groupHomology.inhomogeneousChains A`, sending `[g₁|…|gₙ] ⊗ a` to `[gₙ⁻¹|…|g₁⁻¹] ⊗ a`.
* `TauCeti.groupHomology.leftChainsMap f φ`: the chain map `[g₁|…|gₙ] ⊗ a ↦ [f g₁|…|f gₙ] ⊗ φ a`
  induced by a group homomorphism `f` and a compatible coefficient map `φ`.
* `TauCeti.groupHomology.homologyLeftInhomogeneousChainsIso A n`: the induced isomorphism of the
  `n`-th homology with `groupHomology A n`.

## Main results

* `TauCeti.groupHomology.leftInhomogeneousChains.d_single`: the left-action differential on a
  single bar, with its low-degree cases `d₁₀_single`, `d₂₁_single` and `d₃₂_single`.
* `TauCeti.groupHomology.leftChainsMap_comp_leftInhomogeneousChainsIso_hom`: the comparison
  isomorphism commutes with Mathlib's `groupHomology.chainsMap`.
* `TauCeti.groupHomology.homologyπ_comp_homologyLeftInhomogeneousChainsIso_hom`: the homology
  isomorphism sends the class of a left-action cycle to the class of its image under
  `leftInhomogeneousChainsIso`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.1, equations (7.5)–(7.8).
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapter II.3.
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u

namespace TauCeti.groupHomology

variable {k G : Type u} [CommRing k] [Group G]

variable (A : Rep.{u} k G)

namespace leftInhomogeneousChains

/-- The differential of the inhomogeneous chains with the left-action convention,
`d([g₁|…|gₙ₊₁] ⊗ a) = [g₁|…|gₙ] ⊗ gₙ₊₁a + ∑ⱼ (-1)ⁿ⁺¹⁻ʲ [g₁|…|gⱼgⱼ₊₁|…|gₙ₊₁] ⊗ a +
(-1)ⁿ⁺¹ [g₂|…|gₙ₊₁] ⊗ a`. -/
def d (n : ℕ) : ModuleCat.of k ((Fin (n + 1) → G) →₀ A) ⟶ ModuleCat.of k ((Fin n → G) →₀ A) :=
  ModuleCat.ofHom <| lsum k fun g => lsingle (Fin.init g) ∘ₗ A.ρ (g (Fin.last n)) +
    (Finset.univ.sum fun j : Fin n =>
      (-1 : k) ^ (n - j : ℕ) • lsingle (Fin.contractNth j.castSucc (· * ·) g)) +
    (-1 : k) ^ (n + 1) • lsingle (Fin.tail g)

variable {A} in
@[simp]
lemma d_single (n : ℕ) (g : Fin (n + 1) → G) (a : A) :
    (d A n).hom (single g a) = single (Fin.init g) (A.ρ (g (Fin.last n)) a) +
      (Finset.univ.sum fun j : Fin n =>
        (-1 : k) ^ (n - j : ℕ) • single (Fin.contractNth j.castSucc (· * ·) g) a) +
      (-1 : k) ^ (n + 1) • single (Fin.tail g) a := by
  simp [d]

/-- The isomorphism `[g₁|…|gₙ] ⊗ a ↦ [gₙ⁻¹|…|g₁⁻¹] ⊗ a` of the `n`-chains, which is its own
inverse. -/
def revInvLEquiv (n : ℕ) : ((Fin n → G) →₀ A) ≃ₗ[k] ((Fin n → G) →₀ A) :=
  Finsupp.domLCongr (Fin.revInv G n)

variable {A} in
@[simp]
lemma revInvLEquiv_single {n : ℕ} (g : Fin n → G) (a : A) :
    revInvLEquiv A n (single g a) = single (Fin.revInv G n g) a := by
  simp [revInvLEquiv]

@[simp]
lemma revInvLEquiv_symm (n : ℕ) : (revInvLEquiv A n).symm = revInvLEquiv A n := by
  ext g a : 2
  simp [revInvLEquiv, Finsupp.domLCongr_symm]

/-- Reversing and inverting bars carries the left-action differential to Mathlib's
inverse-action differential. -/
lemma d_comp_revInvLEquiv (n : ℕ) :
    d A n ≫ (revInvLEquiv A n).toModuleIso.hom =
      (revInvLEquiv A (n + 1)).toModuleIso.hom ≫ groupHomology.inhomogeneousChains.d A n := by
  ext g a : 3
  simp only [ModuleCat.hom_comp, LinearEquiv.toModuleIso_hom, LinearMap.coe_comp,
    Function.comp_apply, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, lsingle_apply,
    revInvLEquiv_single]
  rw [d_single, groupHomology.inhomogeneousChains.d_single]
  -- Mathlib's first face is written as a `fun`, which is `Fin.tail` of the reversed tuple.
  have h_tail : (fun i => Fin.revInv G (n + 1) g i.succ) = Fin.revInv G n (Fin.init g) :=
    Fin.tail_revInv g
  simp only [map_add, map_sum, map_smul, revInvLEquiv_single, Fin.revInv_zero, inv_inv, h_tail,
    Fin.sum_univ_castSucc, Fin.contractNth_last, Fin.init_revInv,
    Fin.contractNth_castSucc_revInv, Fin.val_last, Fin.val_castSucc, add_assoc]
  congr 2
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

/-- The left-action differential is Mathlib's inverse-action differential conjugated by the
involution `[g₁|…|gₙ] ⊗ a ↦ [gₙ⁻¹|…|g₁⁻¹] ⊗ a`. -/
lemma d_eq (n : ℕ) :
    d A n = (revInvLEquiv A (n + 1)).toModuleIso.hom ≫
      groupHomology.inhomogeneousChains.d A n ≫ (revInvLEquiv A n).toModuleIso.inv := by
  rw [← Category.assoc, ← d_comp_revInvLEquiv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma d_comp_d (n : ℕ) : d A (n + 1) ≫ d A n = 0 := by
  rw [d_eq, d_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    reassoc_of% (groupHomology.inhomogeneousChains.d_comp_d A n)]
  simp

end leftInhomogeneousChains

open leftInhomogeneousChains

/-- The inhomogeneous chains of `A` with the left-action differential,
`d([g₁|…|gₙ] ⊗ a) = [g₁|…|gₙ₋₁] ⊗ gₙa + ∑ⱼ (-1)ⁿ⁻ʲ [g₁|…|gⱼgⱼ₊₁|…|gₙ] ⊗ a + (-1)ⁿ [g₂|…|gₙ] ⊗ a`.
Its `n`-chains are `Gⁿ →₀ A`, as for `groupHomology.inhomogeneousChains A`. -/
abbrev leftInhomogeneousChains : ChainComplex (ModuleCat k) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of k ((Fin n → G) →₀ A)) (fun n => d A n) (d_comp_d A)

/-- For a finite group and a finite module, the inhomogeneous chains are finite in each degree. -/
instance [Finite G] [Finite A] (n : ℕ) : Finite ((leftInhomogeneousChains A).X n) :=
  .of_equiv _ (Finsupp.equivFunOnFinite (α := Fin n → G) (M := A)).symm

lemma leftInhomogeneousChains.d_def (n : ℕ) :
    (leftInhomogeneousChains A).d (n + 1) n = d A n := by
  simp [leftInhomogeneousChains]

variable {A} in
/-- Two maps out of the left-action `n`-chains agree once they agree on every bar `[g₁|…|gₙ]`. -/
@[ext]
lemma leftInhomogeneousChains.ext {n : ℕ} {M : ModuleCat k}
    {x y : (leftInhomogeneousChains A).X n ⟶ M}
    (h : ∀ g : Fin n → G, ModuleCat.ofHom (lsingle g) ≫ x = ModuleCat.ofHom (lsingle g) ≫ y) :
    x = y :=
  ModuleCat.hom_ext <| lhom_ext' fun g => ModuleCat.hom_ext_iff.1 (h g)

/-- The left-action inhomogeneous chains are isomorphic to Mathlib's inhomogeneous chains, by
`[g₁|…|gₙ] ⊗ a ↦ [gₙ⁻¹|…|g₁⁻¹] ⊗ a` in every degree. -/
def leftInhomogeneousChainsIso :
    leftInhomogeneousChains A ≅ groupHomology.inhomogeneousChains A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (revInvLEquiv A n).toModuleIso) <| by
    rintro i j rfl
    simpa [leftInhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def] using
      (d_comp_revInvLEquiv A j).symm

variable {A}

@[simp]
lemma leftInhomogeneousChainsIso_hom_f_single {n : ℕ} (g : Fin n → G) (a : A) :
    ((leftInhomogeneousChainsIso A).hom.f n).hom (single g a) =
      single (Fin.revInv G n g) a := by
  simp [leftInhomogeneousChainsIso]

@[simp]
lemma leftInhomogeneousChainsIso_inv_f_single {n : ℕ} (g : Fin n → G) (a : A) :
    ((leftInhomogeneousChainsIso A).inv.f n).hom (single g a) =
      single (Fin.revInv G n g) a := by
  simp [leftInhomogeneousChainsIso, LinearEquiv.toModuleIso_inv]

namespace leftInhomogeneousChains

/-- In degree one the left-action differential is `d([g] ⊗ a) = g a - a`. -/
lemma d₁₀_single (g : G) (a : A) :
    (d A 0).hom (single ![g] a) = single ![] (A.ρ g a - a) := by
  rw [d_single, single_sub]
  simp only [Fin.last_zero, Matrix.cons_val_zero, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, zero_add, pow_one, neg_one_smul, sub_eq_add_neg]
  congr 2
  exact Subsingleton.elim _ _

/-- In degree two the left-action differential is
`d([g|g'] ⊗ a) = [g] ⊗ g'a - [gg'] ⊗ a + [g'] ⊗ a`. -/
lemma d₂₁_single (g g' : G) (a : A) :
    (d A 1).hom (single ![g, g'] a) =
      single ![g] (A.ρ g' a) - single ![g * g'] a + single ![g'] a := by
  rw [d_single]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero, pow_one, neg_one_smul, Nat.reduceAdd,
    even_two, Even.neg_one_pow, one_smul, ← sub_eq_add_neg]
  have h_init : Fin.init ![g, g'] = ![g] := by
    ext i
    fin_cases i
    rfl
  have h_contract : Fin.contractNth (Fin.castSucc 0) (· * ·) ![g, g'] = ![g * g'] := by
    ext i
    fin_cases i
    rfl
  have h_tail : Fin.tail ![g, g'] = ![g'] := by
    ext i
    fin_cases i
    rfl
  rw [h_init, h_contract, h_tail]
  simp

/-- In degree three the left-action differential is
`d([g|h|j] ⊗ a) = [g|h] ⊗ ja - [g|hj] ⊗ a + [gh|j] ⊗ a - [h|j] ⊗ a`. -/
lemma d₃₂_single (g h j : G) (a : A) :
    (d A 2).hom (single ![g, h, j] a) =
      single ![g, h] (A.ρ j a) - single ![g, h * j] a + single ![g * h, j] a -
        single ![h, j] a := by
  rw [d_single]
  have h_init : Fin.init ![g, h, j] = ![g, h] := by
    ext i
    fin_cases i <;> rfl
  have h_contract₀ : Fin.contractNth (Fin.castSucc 0) (· * ·) ![g, h, j] = ![g * h, j] := by
    ext i
    fin_cases i <;> rfl
  have h_contract₁ : Fin.contractNth (Fin.castSucc 1) (· * ·) ![g, h, j] = ![g, h * j] := by
    ext i
    fin_cases i <;> rfl
  have h_tail : Fin.tail ![g, h, j] = ![h, j] := by
    ext i
    fin_cases i <;> rfl
  have h_last : ![g, h, j] (Fin.last 2) = j := rfl
  rw [Fin.sum_univ_two, h_init, h_contract₀, h_contract₁, h_tail, h_last]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.reduceSub]
  module

/-- A `k`-linear functional on `1`-chains, given by `[g] ⊗ a ↦ α(g, a)`, vanishes on the
boundaries of `2`-chains exactly when `α` satisfies the cocycle relation
`α(gg', a) = α(g, g'a) + α(g', a)`. -/
lemma lsum_comp_d₂₁_eq_zero_iff {T : Type*} [AddCommMonoid T] [Module k T]
    (α : G → A →ₗ[k] T) :
    (lsum k fun g : Fin 1 → G => α (g 0)) ∘ₗ (d A 1).hom = 0 ↔
      ∀ (g g' : G) (a : A), α (g * g') a = α g (A.ρ g' a) + α g' a := by
  -- A module over a ring is an additive group.
  let := Module.addCommMonoidToAddCommGroup k (M := T)
  constructor
  · intro h g g' a
    have := LinearMap.congr_fun h (single ![g, g'] a)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
    rw [d₂₁_single] at this
    simp only [map_add, map_sub, lsum_single, Matrix.cons_val_zero] at this
    rw [eq_comm, ← sub_eq_zero, ← this]
    abel
  · intro h
    refine lhom_ext fun g a => ?_
    have hg : g = ![g 0, g 1] := by
      ext i
      fin_cases i <;> rfl
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hg, d₂₁_single]
    simp only [map_add, map_sub, lsum_single, Matrix.cons_val_zero, h]
    abel

end leftInhomogeneousChains

variable (A) in
/-- The `n`-th homology of the left-action inhomogeneous chains is the group homology
`Hₙ(G, A)`, through `leftInhomogeneousChainsIso`. -/
def homologyLeftInhomogeneousChainsIso (n : ℕ) :
    (leftInhomogeneousChains A).homology n ≅ groupHomology A n :=
  HomologicalComplex.homologyMapIso (leftInhomogeneousChainsIso A) n

@[simp]
lemma homologyLeftInhomogeneousChainsIso_hom (n : ℕ) :
    (homologyLeftInhomogeneousChainsIso A n).hom =
      HomologicalComplex.homologyMap (leftInhomogeneousChainsIso A).hom n :=
  (rfl)

@[simp]
lemma homologyLeftInhomogeneousChainsIso_inv (n : ℕ) :
    (homologyLeftInhomogeneousChainsIso A n).inv =
      HomologicalComplex.homologyMap (leftInhomogeneousChainsIso A).inv n :=
  (rfl)

/-- The comparison of homology sends the class of a left-action cycle `z` to the class of the
Mathlib cycle obtained from `z` by reversing and inverting its bars. -/
@[reassoc]
lemma homologyπ_comp_homologyLeftInhomogeneousChainsIso_hom (n : ℕ) :
    (leftInhomogeneousChains A).homologyπ n ≫ (homologyLeftInhomogeneousChainsIso A n).hom =
      HomologicalComplex.cyclesMap (leftInhomogeneousChainsIso A).hom n ≫
        groupHomology.π A n := by
  rw [homologyLeftInhomogeneousChainsIso_hom, HomologicalComplex.homologyπ_naturality]

open _root_.groupHomology in
/-- The class in `H₀(G, A)` of the left-action `0`-chain `[] ⊗ a` is `groupHomology.H0π A a`, stated
for a family `x` of elements of `A`. -/
@[reassoc]
lemma liftCycles_lsingle_homologyπ_comp_homologyLeftInhomogeneousChainsIso_hom
    {X : ModuleCat k} (x : X ⟶ ModuleCat.of k A.V)
    (hx : (x ≫ ModuleCat.ofHom (lsingle ![]) : X ⟶ (leftInhomogeneousChains A).X 0) ≫
      (leftInhomogeneousChains A).d 0 ((ComplexShape.down ℕ).next 0) = 0) :
    (leftInhomogeneousChains A).liftCycles (x ≫ ModuleCat.ofHom (lsingle ![])) _ rfl hx ≫
        (leftInhomogeneousChains A).homologyπ 0 ≫ (homologyLeftInhomogeneousChainsIso A 0).hom =
      x ≫ H0π A := by
  have h : (leftInhomogeneousChains A).liftCycles (x ≫ ModuleCat.ofHom (lsingle ![])) _ rfl hx ≫
      HomologicalComplex.cyclesMap (leftInhomogeneousChainsIso A).hom 0 =
        x ≫ (cyclesIso₀ A).inv := by
    rw [← cancel_mono (iCycles A 0), Category.assoc, Category.assoc,
      cyclesIso₀_inv_comp_iCycles, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc]
    refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
    refine (leftInhomogeneousChainsIso_hom_f_single ![] (x.hom y)).trans ?_
    rw [Subsingleton.elim (Fin.revInv G 0 ![]) default]
    simp [chainsIso₀]
  rw [homologyπ_comp_homologyLeftInhomogeneousChainsIso_hom, reassoc_of% h, H0π]

section Functoriality

variable {H : Type u} [Group H] (f : G →* H) {B : Rep.{u} k H} (φ : A ⟶ Rep.res f B)

/-- The chain map `[g₁|…|gₙ] ⊗ a ↦ [f g₁|…|f gₙ] ⊗ φ a` of left-action inhomogeneous chains
induced by a group homomorphism `f : G →* H` and a coefficient map `φ : A ⟶ Res_f B`. It is
Mathlib's `groupHomology.chainsMap f φ` transported along the comparison isomorphisms. -/
def leftChainsMap : leftInhomogeneousChains A ⟶ leftInhomogeneousChains B :=
  (leftInhomogeneousChainsIso A).hom ≫ groupHomology.chainsMap f φ ≫
    (leftInhomogeneousChainsIso B).inv

@[simp]
lemma leftChainsMap_f_single {n : ℕ} (g : Fin n → G) (a : A) :
    ((leftChainsMap f φ).f n).hom (single g a) = single (f ∘ g) (φ.hom a) := by
  simp only [leftChainsMap, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  rw [leftInhomogeneousChainsIso_hom_f_single, groupHomology.chainsMap_f_single,
    leftInhomogeneousChainsIso_inv_f_single, Fin.comp_revInv, Fin.revInv_revInv]

/-- `leftChainsMap_f_single` as an identity of morphisms, the counterpart of Mathlib's
`groupHomology.lsingle_comp_chainsMap_f`. -/
@[reassoc (attr := simp)]
lemma lsingle_comp_leftChainsMap_f {n : ℕ} (g : Fin n → G) :
    ModuleCat.ofHom (lsingle g) ≫ (leftChainsMap f φ).f n =
      ModuleCat.ofHom (lsingle (f ∘ g) ∘ₗ φ.hom.toLinearMap) :=
  ModuleCat.hom_ext <| LinearMap.ext fun a ↦ leftChainsMap_f_single f φ g a

@[reassoc (attr := simp)]
lemma leftChainsMap_comp_leftInhomogeneousChainsIso_hom :
    leftChainsMap f φ ≫ (leftInhomogeneousChainsIso B).hom =
      (leftInhomogeneousChainsIso A).hom ≫ groupHomology.chainsMap f φ := by
  simp [leftChainsMap]

@[simp]
lemma leftChainsMap_id : leftChainsMap (MonoidHom.id G) (𝟙 A) = 𝟙 _ := by
  simp [leftChainsMap]

lemma leftChainsMap_comp {K : Type u} [Group K] (g : H →* K) {C : Rep.{u} k K}
    (ψ : B ⟶ Rep.res g C) :
    leftChainsMap (g.comp f) (φ ≫ (Rep.resFunctor f).map ψ) =
      leftChainsMap f φ ≫ leftChainsMap g ψ := by
  simp only [leftChainsMap]
  rw [groupHomology.chainsMap_comp]
  simp

/-- The left-action chain maps of a commutative square of groups and coefficients commute. -/
@[reassoc]
lemma leftChainsMap_comp_leftChainsMap_of_comm {G' H' : Type u} [Group G'] [Group H']
    {A' : Rep.{u} k G'} {B' : Rep.{u} k H'} {f : G →* H} {φ : A ⟶ Rep.res f B} {f' : G' →* H'}
    {φ' : A' ⟶ Rep.res f' B'} {a : G →* G'} {α : A ⟶ Rep.res a A'} {b : H →* H'}
    {β : B ⟶ Rep.res b B'} (hab : f'.comp a = b.comp f)
    (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    leftChainsMap a α ≫ leftChainsMap f' φ' = leftChainsMap f φ ≫ leftChainsMap b β := by
  ext n g x : 4
  simp [← Function.comp_assoc, ← MonoidHom.coe_comp, hab, hαβ]

/-- The chain map induced by a surjective group homomorphism and an epimorphism of coefficients is
an epimorphism. -/
lemma epi_leftChainsMap (hf : Function.Surjective f) [Epi φ] : Epi (leftChainsMap f φ) := by
  have : Epi (groupHomology.chainsMap f φ) :=
    HomologicalComplex.epi_of_epi_f _ (groupHomology.chainsMap_f_map_epi f φ hf)
  unfold leftChainsMap
  infer_instance

/-- The comparison of homology commutes with the maps induced by `f` and `φ`: on
left-action chains by `leftChainsMap f φ`, and on group homology by `groupHomology.map f φ`. -/
@[reassoc]
lemma homologyMap_leftChainsMap_comp_homologyLeftInhomogeneousChainsIso_hom (n : ℕ) :
    HomologicalComplex.homologyMap (leftChainsMap f φ) n ≫
        (homologyLeftInhomogeneousChainsIso B n).hom =
      (homologyLeftInhomogeneousChainsIso A n).hom ≫ groupHomology.map f φ n := by
  simp only [homologyLeftInhomogeneousChainsIso_hom, groupHomology.map,
    ← HomologicalComplex.homologyMap_comp,
    leftChainsMap_comp_leftInhomogeneousChainsIso_hom]

end Functoriality

end TauCeti.groupHomology
