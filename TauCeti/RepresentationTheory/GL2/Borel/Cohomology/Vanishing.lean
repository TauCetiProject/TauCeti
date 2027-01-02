/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.Borel.Cohomology.Basic
public import TauCeti.RepresentationTheory.GL2.Borel.Resonance
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.FieldTheory.Finite.Card
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Vanishing of Borel cohomology for symmetric powers

Let `p` be a prime, `F` a finite field with `#F = p ^ r`, `E` a field, and `φ : F →+* E` a ring
homomorphism. Let `T` be a subgroup of the diagonal torus `Fˣ × Fˣ`, and let `B ≤ GL₂(F)` be the
subgroup of the Borel attached to `T`. Write `Symᵏ = Symᵏ(E²)` for the symmetric power with
`GL₂(F)` acting through `φ`, with determinant twist `detʲ`. This module deduces vanishing of
`H¹` of twisted symmetric powers from the resonance criterion of
`TauCeti.RepresentationTheory.GL2.Borel.Resonance`; the coefficient representation and its torus
and unipotent action formulas live in `TauCeti.RepresentationTheory.GL2.Borel.Cohomology.Basic`,
and the cocycle normalization and coboundary arguments are carried out here.

## Main results

* `TauCeti.GL2.subsingleton_H1_symPowerDetTwistRep_subgroupOfTorus`: `H¹(B, Symᵏ ⊗ detʲ) = 0`
  for the subgroup `B` of the Borel attached to a diagonal subtorus when `k < p` and every resonance
  has Frobenius index `0` and monomial index below `k`.
* `TauCeti.GL2.subsingleton_H1_symPowerDetTwistRep_of_subgroupOfTorus_le`:
  `H¹(G, Symᵏ ⊗ detʲ) = 0` for an injective homomorphism `ι : G →* GL₂(F)` with
  `B ≤ ι(G)` and `p ∤ [ι(G) : B]`, when `k < p` and every resonance on `T` has Frobenius index
  `0` and monomial index below `k`.
* `TauCeti.GL2.subsingleton_H1_symPowerDetTwistRep_sl2`: `H¹(SL₂(F), Symᵏ ⊗ detʲ) = 0` for
  `p ≥ 5`, `k < p`, and every `j : ℤ`, unless `r = 1` and `k = p - 3`.
* `TauCeti.GL2.subsingleton_H1_symPowerDetTwistRep_gl2_symTwoDetInv`:
  `H¹(GL₂(F), Sym² ⊗ det⁻¹) = 0` for `p ≥ 5`.

The symmetric-power vanishing statements use the split-torus resonance criterion from
`TauCeti.RepresentationTheory.GL2.Borel.Resonance`. The last result is the symmetric-power model
of the trace-zero adjoint representation `ad⁰`; the equivariant identification of `ad⁰` with
`Sym² ⊗ det⁻¹` is not proved here. For the cohomological application see Clozel–Harris–Taylor
(2008), proof of Corollary 2.5.4, and Darmon–Diamond–Taylor (2007), Lemma 2.48.
-/

public section

open TauCeti Matrix Polynomial CategoryTheory
open _root_.groupCohomology TauCeti.groupCohomology
open scoped TensorProduct

namespace TauCeti.GL2

section TorusNormalization

universe u

variable {F E : Type u} [Field F] [Field E]

/-- Over a finite field `F`, every one-cocycle of the Borel subgroup attached to `T` is
cohomologous to one that vanishes on the diagonal torus `T`. -/
private theorem torus_normalized_cocycle [Finite F] (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j))) :
    ∃ c' : cocycles₁ (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)),
      (∀ t : T, c' (GL2Borel.torusToSubgroupOfTorus T t) = 0) ∧
        H1π (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)) c' =
          H1π (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)) c := by
  exact exists_forall_apply_eq_zero_and_H1π_eq_of_isUnit_natCard
    (A := Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j))
    (GL2Borel.torusToSubgroupOfTorus T)
    (TauCeti.FiniteField.isUnit_natCard_subgroup_units_prod_units φ T) c

/-- Restriction of `H¹` of the Borel subgroup to the range of the unipotent subgroup is
injective when `F` is finite. -/
private theorem injective_map_unipotent_range [Finite F] (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    Function.Injective (groupCohomology.map
      ((GL2Borel.unipotentToSubgroupOfTorus T).toMonoidHom.range).subtype
      (𝟙 (Rep.res ((GL2Borel.unipotentToSubgroupOfTorus T).toMonoidHom.range).subtype
        (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)))) 1) := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let B := GL2Borel.subgroupOfTorus T
  let A : Rep E B := Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)
  let U : Subgroup B := (GL2Borel.unipotentToSubgroupOfTorus T).toMonoidHom.range
  have hinjU : Function.Injective (GL2Borel.unipotentToSubgroupOfTorus T).toMonoidHom := by
    intro a b h
    rw [AddChar.toMonoidHom_apply, AddChar.toMonoidHom_apply] at h
    exact Multiplicative.ext (GL2Borel.unipotentToSubgroupOfTorus_injective T h)
  have hUequiv : Multiplicative F ≃* U :=
    MonoidHom.ofInjective (f := (GL2Borel.unipotentToSubgroupOfTorus T).toMonoidHom) hinjU
  have hUcard : Nat.card U = Nat.card F := by
    rw [← Nat.card_congr hUequiv.toEquiv, Nat.card_congr Multiplicative.toAdd]
  have hindex : U.index = Nat.card T := by
    have hmul : Nat.card F * U.index = Nat.card T * Nat.card F := by
      conv_lhs => rw [← hUcard]
      rw [Subgroup.card_mul_index, GL2Borel.natCard_subgroupOfTorus]
    rw [mul_comm (Nat.card T) (Nat.card F)] at hmul
    have hFpos : 0 < Nat.card F := by
      have : Fintype F := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨0⟩
    exact Nat.mul_left_cancel hFpos hmul
  have hunit : IsUnit (U.index : E) := by
    rw [hindex]
    exact TauCeti.FiniteField.isUnit_natCard_subgroup_units_prod_units φ T
  have hbij : Function.Bijective (fun a : A => U.index • a) := by
    simpa only [Units.smul_def, IsUnit.unit_spec, Nat.cast_smul_eq_nsmul] using
      (MulAction.bijective hunit.unit : Function.Bijective fun a : A => hunit.unit • a)
  exact map_subtype_injective_of_bijective_nsmul U hbij 1

/-- Vanishing of `H¹` for `Symᵏ(E²) ⊗ detʲ` on a subgroup of `G` pulls back along an
isomorphism with the subgroup of the Borel attached to `T`. -/
private theorem subsingleton_H1_symPowerDetTwistRep_comap (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) {G : Type u} [Group G]
    (ι : G →* GL (Fin 2) F) (hι : Function.Injective ι)
    (hB : GL2Borel.subgroupOfTorus T ≤ ι.range)
    (hmain : Subsingleton (H1 (Rep.of
      ((symPowerDetTwistRep φ k j).comp (GL2Borel.subgroupOfTorus T).subtype)))) :
    Subsingleton (H1 (Rep.res ((GL2Borel.subgroupOfTorus T).comap ι).subtype
      (Rep.of ((symPowerDetTwistRep φ k j).comp ι)))) := by
  let S : Subgroup G := (GL2Borel.subgroupOfTorus T).comap ι
  let A : Rep E G := Rep.of ((symPowerDetTwistRep φ k j).comp ι)
  let eS : S ≃* GL2Borel.subgroupOfTorus T :=
    (S.equivMapOfInjective ι hι).trans
      (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self hB))
  have heS : ∀ y : S, (eS y : GL (Fin 2) F) = ι y := by
    intro y
    simp [eS, Subgroup.coe_equivMapOfInjective_apply]
  have hcompat : ∀ g : GL2Borel.subgroupOfTorus T,
      (LinearEquiv.refl E (Sym[E]^k(Fin 2 → E))) ∘ₗ
          (Rep.of ((symPowerDetTwistRep φ k j).comp
            (GL2Borel.subgroupOfTorus T).subtype)).ρ g =
        (Rep.res S.subtype A).ρ (eS.symm g) ∘ₗ
          (LinearEquiv.refl E (Sym[E]^k(Fin 2 → E))) := by
    intro g
    have hcoe : (GL2Borel.subgroupOfTorus T).subtype g = ι (eS.symm g) := by
      have h := heS (eS.symm g)
      rw [eS.apply_symm_apply] at h
      exact h
    apply LinearMap.ext
    intro v
    change (Rep.of ((symPowerDetTwistRep φ k j).comp
        (GL2Borel.subgroupOfTorus T).subtype)).ρ g v =
      (Rep.res S.subtype A).ρ (eS.symm g) v
    conv_lhs => rw [Rep.of_ρ, MonoidHom.comp_apply]
    conv_rhs => rw [Rep.coe_res_obj_ρ']
    change (symPowerDetTwistRep φ k j)
        ((GL2Borel.subgroupOfTorus T).subtype g) v =
      (symPowerDetTwistRep φ k j) (ι (S.subtype (eS.symm g))) v
    rw [hcoe]
    rfl
  exact subsingleton_of_mulEquiv (e := eS.symm)
    (A := Rep.res S.subtype A)
    (B := Rep.of ((symPowerDetTwistRep φ k j).comp
      (GL2Borel.subgroupOfTorus T).subtype))
    (e' := LinearEquiv.refl E (Sym[E]^k(Fin 2 → E))) (n := 1) hcompat hmain

end TorusNormalization

section BorelH1

universe u

variable {F E : Type u} [Field F] [Field E] {p r : ℕ} [Fact p.Prime]

/-- A Borel one-cocycle vanishing on the torus is equivariant under conjugation on the unipotent
radical. -/
private theorem cocycle_torusToSubgroupOfTorus_conj (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)))
    (hc_t : ∀ t : T, c (GL2Borel.torusToSubgroupOfTorus T t) = 0) (t : T) (x : F) :
    c (GL2Borel.unipotentToSubgroupOfTorus T (((t.val.1 / t.val.2 : Fˣ) : F) * x)) =
      subgroupOfTorusSymPowerDetTwistRep φ T k j
        (GL2Borel.torusToSubgroupOfTorus T t)
        (c (GL2Borel.unipotentToSubgroupOfTorus T x)) := by
  rw [← GL2Borel.torusToSubgroupOfTorus_conj_unipotentToSubgroupOfTorus t x]
  simpa [Rep.of_ρ] using cocycles₁_apply_conj_of_apply_eq_zero c (hc_t t)

/-- Under the resonance criterion, a torus-normalized Borel cocycle restricts on the unipotent
radical to a coboundary. -/
private theorem exists_unipotent_coboundary (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (c : cocycles₁ (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)))
    (hc_t : ∀ t : T, c (GL2Borel.torusToSubgroupOfTorus T t) = 0) :
    ∃ v : Sym[E]^k(Fin 2 → E), ∀ x : F,
      c (GL2Borel.unipotentToSubgroupOfTorus T x) =
        subgroupOfTorusSymPowerDetTwistRep φ T k j
          (GL2Borel.unipotentToSubgroupOfTorus T x) v - v := by
  let f : F → E[X] := fun x =>
    symFinTwoToPolynomial (E := E) k (c (GL2Borel.unipotentToSubgroupOfTorus T x))
  have hd : ∀ x, (f x).natDegree ≤ k := fun x => natDegree_symFinTwoToPolynomial_le k _
  have hf : ∀ x y, f (x + y) = f x + Polynomial.taylor (φ x) (f y) := by
    intro x y
    dsimp only [f]
    rw [AddChar.map_add_eq_mul, cocycles₁_map_mul c]
    rw [map_add,
      symFinTwoToPolynomial_subgroupOfTorusSymPowerDetTwistRep_unipotentToSubgroupOfTorus]
    rw [add_comm]
  have ht : ∀ (t : T) (x : F) (m : ℕ),
      (f (((t.val.1 / t.val.2 : Fˣ) : F) * x)).coeff m =
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (f x).coeff m := by
    intro t x m
    dsimp only [f]
    rw [cocycle_torusToSubgroupOfTorus_conj φ T k j c hc_t t x]
    have hcoeff :=
      coeff_symFinTwoToPolynomial_subgroupOfTorusSymPowerDetTwistRep_torusToSubgroupOfTorus
        φ T k j t
        (c (GL2Borel.unipotentToSubgroupOfTorus T x)) m
    by_cases hm : m ≤ k
    · simpa only [hm, ↓reduceIte] using hcoeff
    · rw [hcoeff]
      simp only [hm, ↓reduceIte]
      have hzero :
          (symFinTwoToPolynomial (E := E) k
            (c (GL2Borel.unipotentToSubgroupOfTorus T x))).coeff m = 0 := by
        simp [coeff_symFinTwoToPolynomial, hm]
      rw [hzero, mul_zero]
  obtain ⟨P, hPdeg, hP⟩ := exists_eq_taylor_sub_of_forall_isResonance
    (φ := φ) (a := fun t : T => t.val.1) (d := fun t : T => t.val.2)
    (k := k) (j := j) hF hk hres f hd hf ht
  let P' : Polynomial.degreeLE E k :=
    ⟨P, Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hPdeg)⟩
  let v : Sym[E]^k(Fin 2 → E) := (symFinTwoEquivDegreeLE (E := E) k).symm P'
  have hv : symFinTwoToPolynomial (E := E) k v = P :=
    symFinTwoToPolynomial_symFinTwoEquivDegreeLE_symm k P'
  refine ⟨v, fun x => ?_⟩
  apply symFinTwoToPolynomial_injective k
  rw [map_sub,
    symFinTwoToPolynomial_subgroupOfTorusSymPowerDetTwistRep_unipotentToSubgroupOfTorus, hv]
  exact hP x

/-- If `#F = p ^ r`, `k < p`, and every resonance on `T` has Frobenius index `0` and monomial
index below `k`, then `H¹(B, Symᵏ(E²) ⊗ detʲ) = 0` for the subgroup `B` of the Borel attached
to `T`. -/
theorem subsingleton_H1_symPowerDetTwistRep_subgroupOfTorus (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k) :
    Subsingleton (H1 (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j))) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : Fintype T := Fintype.ofFinite T
  let B := GL2Borel.subgroupOfTorus T
  let A : Rep E B := Rep.of (subgroupOfTorusSymPowerDetTwistRep φ T k j)
  let U : Subgroup B := (GL2Borel.unipotentToSubgroupOfTorus T).toMonoidHom.range
  have hinj : Function.Injective (groupCohomology.map U.subtype
      (𝟙 (Rep.res U.subtype A)) 1) :=
    injective_map_unipotent_range φ T k j
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  induction ξ using H1_induction_on with
  | h c =>
    obtain ⟨c', hc't, hclass⟩ := torus_normalized_cocycle φ T k j c
    obtain ⟨v, hcU⟩ := exists_unipotent_coboundary φ hF T k j hk hres c' hc't
    have hres0 : (resNatTrans E U.subtype 1).app A (H1π A c') = 0 :=
      (resNatTrans_app_H1π_eq_zero_iff A c').2 <| by
        refine ⟨v, fun g hg => ?_⟩
        rcases hg with ⟨x, rfl⟩
        have hx : (GL2Borel.unipotentToSubgroupOfTorus T).toMonoidHom x =
            GL2Borel.unipotentToSubgroupOfTorus T x.toAdd := AddChar.toMonoidHom_apply _ x
        rw [hx]
        simpa [A, Rep.of_ρ] using (hcU x.toAdd).symm
    have hzero : groupCohomology.map U.subtype (𝟙 (Rep.res U.subtype A)) 1
        (H1π A c') = 0 := by
      rw [← resNatTrans_app]
      exact hres0
    have hc'0 : H1π A c' = 0 := hinj (by rw [hzero, map_zero])
    exact hclass.symm.trans hc'0

/-- If `ι : G →* GL₂(F)` is injective and `B ≤ ι(G) ≤ GL₂(F)` with `p ∤ [ι(G) : B]`,
`k < p`, and every resonance on `T` has Frobenius index `0` and monomial index below `k`, then
`H¹(G, Symᵏ(E²) ⊗ detʲ) = 0`. -/
theorem subsingleton_H1_symPowerDetTwistRep_of_subgroupOfTorus_le (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (T : Subgroup (Fˣ × Fˣ)) {G : Type u} [Group G]
    (ι : G →* GL (Fin 2) F) (hι : Function.Injective ι)
    (hB : GL2Borel.subgroupOfTorus T ≤ ι.range) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (hcop : Nat.Coprime ((GL2Borel.subgroupOfTorus T).relIndex ι.range) p) :
    Subsingleton (H1 (Rep.of ((symPowerDetTwistRep φ k j).comp ι))) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : CharP F p := TauCeti.FiniteField.charP_of_natCard_eq_prime_pow hF
  have : CharP E p := charP_of_injective_ringHom φ.injective p
  let ρ := symPowerDetTwistRep φ k j
  let A : Rep E G := Rep.of (ρ.comp ι)
  let S : Subgroup G := (GL2Borel.subgroupOfTorus T).comap ι
  have hS : Function.Injective (groupCohomology.map S.subtype
      (𝟙 (Rep.res S.subtype A)) 1) := by
    refine TauCeti.groupCohomology.map_subtype_injective_of_coprime S (m := p) ?_ ?_ 1
    · intro a
      rw [← Nat.cast_smul_eq_nsmul E p a, CharP.cast_eq_zero, zero_smul]
    · have hindex : S.index = (GL2Borel.subgroupOfTorus T).relIndex ι.range := by
        rw [← Subgroup.relIndex_top_right (H := S),
          Subgroup.relIndex_comap (H := GL2Borel.subgroupOfTorus T) ι ⊤,
          Subgroup.map_top ι]
      rwa [hindex]
  have hResSub : Subsingleton (H1 (Rep.res S.subtype A)) := by
    have hmain : Subsingleton (H1 (Rep.of
        ((symPowerDetTwistRep φ k j).comp (GL2Borel.subgroupOfTorus T).subtype))) := by
      simpa only [subgroupOfTorusSymPowerDetTwistRep_eq_comp] using
        (subsingleton_H1_symPowerDetTwistRep_subgroupOfTorus φ hF T k j hk hres)
    exact subsingleton_H1_symPowerDetTwistRep_comap φ T k j ι hι hB hmain
  constructor
  intro x y
  apply hS
  exact Subsingleton.elim _ _

/-- Borel `H¹` vanishing for `Symᵏ ⊗ detʲ` on the determinant-one Borel subgroup of `GL₂(F)`,
for `p ≥ 5`, `k < p`, and every `j : ℤ`, unless `r = 1` and `k = p - 3`. -/
theorem subsingleton_H1_symPowerDetTwistRep_subgroupOfTorus_diagTorusSL2 (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (k : ℕ) (j : ℤ) (hk : k < p) (hp : 5 ≤ p)
    (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of (subgroupOfTorusSymPowerDetTwistRep φ
      (GL2.diagTorusSL2 F) k j))) :=
  subsingleton_H1_symPowerDetTwistRep_subgroupOfTorus φ hF (GL2.diagTorusSL2 F) k j hk
    (eq_zero_and_lt_of_isResonance_diagTorusSL2 hF k j hk hp hnot)

/-- Vanishing of `H¹(SL₂(F), Symᵏ ⊗ detʲ)` for every `j : ℤ`, `p ≥ 5` and `k < p`, unless
`r = 1` and `k = p - 3`. -/
theorem subsingleton_H1_symPowerDetTwistRep_sl2 (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (k : ℕ) (j : ℤ) (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of
      ((symPowerDetTwistRep φ k j).comp
        (SpecialLinearGroup.toGL (n := Fin 2) (R := F))))) := by
  classical
  have hp' : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp'.ne_zero hF
  let T := GL2.diagTorusSL2 F
  have hB : GL2Borel.subgroupOfTorus T ≤
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range :=
    GL2Borel.subgroupOfTorus_diagTorusSL2_le_range_toGL (F := F)
  have hcop : Nat.Coprime ((GL2Borel.subgroupOfTorus T).relIndex
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range) p := by
    simpa [T] using
      GL2Borel.coprime_relIndex_subgroupOfTorus_diagTorusSL2_range_toGL (F := F) hF
  exact subsingleton_H1_symPowerDetTwistRep_of_subgroupOfTorus_le φ hF T
    (SpecialLinearGroup.toGL (n := Fin 2) (R := F))
    SpecialLinearGroup.toGL_injective hB k j hk
    (eq_zero_and_lt_of_isResonance_diagTorusSL2 hF k j hk hp hnot) hcop

/-- Vanishing of `H¹(GL₂(F), Sym² ⊗ det⁻¹)` for `p ≥ 5`. -/
theorem subsingleton_H1_symPowerDetTwistRep_gl2_symTwoDetInv (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (hp : 5 ≤ p) :
    Subsingleton (H1 (Rep.of (symPowerDetTwistRep φ 2 (-1)))) := by
  classical
  have hp' : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp'.ne_zero hF
  have hk : 2 < p := by omega
  have hres : ∀ (i : Fin (2 + 1)) (s : Fin r),
      IsResonance (fun t : (⊤ : Subgroup (Fˣ × Fˣ)) => t.val.1)
        (fun t : (⊤ : Subgroup (Fˣ × Fˣ)) => t.val.2) p 2 (-1) i s →
        s.val = 0 ∧ i.val < 2 := by
    intro i s h
    have h' : IsResonance (Prod.fst : Fˣ × Fˣ → Fˣ) Prod.snd p 2 (-1) i s := by
      rw [isResonance_iff]
      intro t
      simpa using (isResonance_iff.1 h) ⟨t, Subgroup.mem_top t⟩
    have h'' := (isResonance_gl2_adjoint_iff hF hp i s).1 h'
    exact ⟨h''.2, by omega⟩
  have hrange : (MonoidHom.id (GL (Fin 2) F)).range = ⊤ := by
    ext g
    simp
  have hcop : Nat.Coprime
      ((GL2Borel.subgroupOfTorus (⊤ : Subgroup (Fˣ × Fˣ))).relIndex
        (MonoidHom.id (GL (Fin 2) F)).range) p := by
    rw [hrange]
    exact GL2Borel.coprime_relIndex_subgroupOfTorus_top (F := F) hF
  have hB : GL2Borel.subgroupOfTorus (⊤ : Subgroup (Fˣ × Fˣ)) ≤
      (MonoidHom.id (GL (Fin 2) F)).range := by
    rw [hrange]
    exact le_top
  have h := subsingleton_H1_symPowerDetTwistRep_of_subgroupOfTorus_le φ hF
    (⊤ : Subgroup (Fˣ × Fˣ)) (MonoidHom.id (GL (Fin 2) F)) Function.injective_id
    hB 2 (-1) hk hres hcop
  simpa using h

end BorelH1

end TauCeti.GL2
