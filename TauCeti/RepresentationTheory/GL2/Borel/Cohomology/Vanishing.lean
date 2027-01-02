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
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Evaluation
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Vanishing of Borel cohomology for symmetric powers

This module deduces vanishing of `H¹` of twisted symmetric powers from the resonance criterion of
`TauCeti.GL2.Borel.Resonance`. The Borel subgroups, the polynomial model and the explicit
torus and unipotent action formulas are supplied by
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel`,
`TauCeti.LinearAlgebra.SymmetricPower.FinTwo`,
`TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.FinTwo` and
`TauCeti.RepresentationTheory.GL2.Borel.Cohomology.Basic`; the cocycle normalization and
coboundary arguments are carried out in this module.

## Main results

* `TauCeti.GL2.subsingleton_H1_borelCoeffRep`: `H¹(B, Symᵏ ⊗ detʲ) = 0` for a Borel
  subgroup `B` attached to a diagonal subtorus when `k < p` and every resonance has Frobenius
  index `0` and monomial index below `k`.
* `TauCeti.GL2.subsingleton_H1_of_borel_le`: `H¹(G, Symᵏ ⊗ detʲ) = 0` for `B ≤ G ≤ GL₂(F)` with
  `p ∤ [G : B]`, when `k < p` and every resonance on `T` has Frobenius index `0` and monomial
  index below `k`.
* `TauCeti.GL2.subsingleton_H1_sl2_symPower`: `H¹(SL₂(F), Symᵏ) = 0` for `p ≥ 5`,
  `k < p`, unless `r = 1` and `k = p - 3`.
* `TauCeti.GL2.subsingleton_H1_gl2_symTwoDetInv`: `H¹(GL₂(F), Sym² ⊗ det⁻¹) = 0` for `p ≥ 5`.

The symmetric-power and adjoint-coefficient vanishing statements use the split-torus resonance
criterion from `TauCeti.GL2.Borel.Resonance`. For the cohomological application see
Clozel–Harris–Taylor (2008), proof of Corollary 2.5.4, and Darmon–Diamond–Taylor (2007),
Lemma 2.48.
-/

public section

open TauCeti Matrix Polynomial CategoryTheory
open _root_.groupCohomology TauCeti.groupCohomology
open scoped TensorProduct

namespace TauCeti.GL2

section TorusNormalization

universe u

variable {F E : Type u} [Field F] [Field E]

/-- Subtracting a torus-averaged primitive makes a Borel cocycle vanish on the diagonal
torus, without changing its cohomology class. -/
private theorem torus_normalized_cocycle [Finite F] (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j))) :
    ∃ c' : cocycles₁ (Rep.of (borelCoeffRep φ T k j)),
      (∀ t : T, c' (torusToBorel T t) = 0) ∧
        H1π (Rep.of (borelCoeffRep φ T k j)) c' =
          H1π (Rep.of (borelCoeffRep φ T k j)) c := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let B := borelSubgroup T
  let M := Sym[E]^k(Fin 2 → E)
  let A : Rep E B := Rep.of (borelCoeffRep φ T k j)
  let AT : Rep E T := Rep.res (torusToBorel T) A
  let cT : cocycles₁ AT := mapCocycles₁ (torusToBorel T) (𝟙 AT) c
  have hcardT : IsUnit (Nat.card T : E) :=
    TauCeti.FiniteField.isUnit_natCard_subgroup_units φ T
  have hsub : Subsingleton (H1 AT) := subsingleton_of_isUnit_natCard AT hcardT 0
  obtain ⟨v0, hv0⟩ :=
    (H1π_eq_zero_iff_exists_forall cT).1 (hsub.elim (H1π AT cT) 0)
  refine ⟨c - d₀₁ToCocycles₁ A v0, ?_, H1π_sub_d₀₁ToCocycles₁ c v0⟩
  intro t
  have hT : AT.ρ t v0 - v0 = cT t := hv0 t
  have hCT : (cT : T → M) t = c (torusToBorel T t) := by
    dsimp only [cT]
    rw [TauCeti.groupCohomology.mapCocycles₁_apply]
    simp [AT]
  have hT' : borelCoeffRep φ T k j (torusToBorel T t) v0 - v0 =
      c (torusToBorel T t) := by
    simpa [A, AT, hCT, Rep.of_ρ] using hT
  exact sub_d₀₁ToCocycles₁_apply_eq_zero (A := A) (by simpa [A, Rep.of_ρ] using hT')

/-- Restriction of `H¹` of the Borel subgroup to the range of the unipotent subgroup is
injective when `T` is finite. -/
private theorem injective_map_unipotent_range [Finite F] (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    Function.Injective (groupCohomology.map
      ((unipotentToBorel T).toMonoidHom.range).subtype
      (𝟙 (Rep.res ((unipotentToBorel T).toMonoidHom.range).subtype
        (Rep.of (borelCoeffRep φ T k j)))) 1) := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let B := borelSubgroup T
  let A : Rep E B := Rep.of (borelCoeffRep φ T k j)
  let U : Subgroup B := (unipotentToBorel T).toMonoidHom.range
  have hinjU : Function.Injective (unipotentToBorel T).toMonoidHom := by
    intro a b h
    rw [AddChar.toMonoidHom_apply, AddChar.toMonoidHom_apply] at h
    have h' : ((unipotentToBorel T a.toAdd : borelSubgroup T) : GL (Fin 2) F) =
        ((unipotentToBorel T b.toAdd : borelSubgroup T) : GL (Fin 2) F) :=
      congrArg Subtype.val h
    rw [coe_unipotentToBorel, coe_unipotentToBorel] at h'
    exact Multiplicative.ext (Matrix.GeneralLinearGroup.injective_upperRightHom h')
  have hUequiv : Multiplicative F ≃* U :=
    MonoidHom.ofInjective (f := (unipotentToBorel T).toMonoidHom) hinjU
  have hUcard : Nat.card U = Nat.card F := by
    rw [← Nat.card_congr hUequiv.toEquiv, Nat.card_congr Multiplicative.toAdd]
  have hindex : U.index = Nat.card T := by
    have hmul : Nat.card F * U.index = Nat.card T * Nat.card F := by
      conv_lhs => rw [← hUcard]
      rw [Subgroup.card_mul_index, natCard_borelSubgroup]
    rw [mul_comm (Nat.card T) (Nat.card F)] at hmul
    have hFpos : 0 < Nat.card F := by
      have : Fintype F := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨0⟩
    exact Nat.mul_left_cancel hFpos hmul
  have hunit : IsUnit (U.index : E) := by
    rw [hindex]
    exact TauCeti.FiniteField.isUnit_natCard_subgroup_units φ T
  have hbij : Function.Bijective (fun a : A => U.index • a) := by
    simpa only [Units.smul_def, IsUnit.unit_spec, Nat.cast_smul_eq_nsmul] using
      (MulAction.bijective hunit.unit : Function.Bijective fun a : A => hunit.unit • a)
  exact map_subtype_injective_of_bijective_nsmul U hbij 1

end TorusNormalization

section BorelH1

universe u

variable {F E : Type u} [Field F] [Field E] {p r : ℕ} [Fact p.Prime]

/-- A Borel one-cocycle vanishing on the torus is equivariant under conjugation on the unipotent
radical. -/
private theorem cocycle_torusToBorel_conj (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j)))
    (hc_t : ∀ t : T, c (torusToBorel T t) = 0) (t : T) (x : F) :
    c (unipotentToBorel T (((t.val.1 / t.val.2 : Fˣ) : F) * x)) =
      borelCoeffRep φ T k j (torusToBorel T t) (c (unipotentToBorel T x)) := by
  have h := cocycles₁_map_inv_mul_mul c (torusToBorel T t)⁻¹ (unipotentToBorel T x)
  have hck : c (torusToBorel T t)⁻¹ = 0 := by
    rw [← map_inv]
    exact hc_t t⁻¹
  have hconj : (torusToBorel T t)⁻¹⁻¹ * unipotentToBorel T x * (torusToBorel T t)⁻¹ =
      unipotentToBorel T (((t.val.1 / t.val.2 : Fˣ) : F) * x) := by
    rw [inv_inv]
    exact torusToBorel_conj_unipotentToBorel t x
  have h' : (borelCoeffRep φ T k j (torusToBorel T t)⁻¹)
      (c (unipotentToBorel T (((t.val.1 / t.val.2 : Fˣ) : F) * x))) =
      c (unipotentToBorel T x) := by
    simpa only [Rep.of_ρ, hconj, hck, map_zero, neg_zero, zero_sub, zero_add] using h
  have hmul : (borelCoeffRep φ T k j (torusToBorel T t)) *
      (borelCoeffRep φ T k j (torusToBorel T t)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have h2 := congrArg (borelCoeffRep φ T k j (torusToBorel T t)) h'
  rw [← mul_apply_eq_comp, hmul, one_apply_eq_self] at h2
  exact h2

/-- Under the resonance criterion, a torus-normalized Borel cocycle restricts on the unipotent
radical to a coboundary. -/
private theorem exists_unipotent_coboundary (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j)))
    (hc_t : ∀ t : T, c (torusToBorel T t) = 0) :
    ∃ v : Sym[E]^k(Fin 2 → E), ∀ x : F,
      c (unipotentToBorel T x) =
        borelCoeffRep φ T k j (unipotentToBorel T x) v - v := by
  let f : F → E[X] := fun x => symToPoly (E := E) k (c (unipotentToBorel T x))
  have hd : ∀ x, (f x).natDegree ≤ k := fun x => natDegree_symToPoly_le k _
  have hf : ∀ x y, f (x + y) = f x + Polynomial.taylor (φ x) (f y) := by
    intro x y
    dsimp only [f]
    rw [AddChar.map_add_eq_mul, cocycles₁_map_mul c]
    rw [map_add, symToPoly_borelCoeffRep_unipotentToBorel]
    rw [add_comm]
  have ht : ∀ (t : T) (x : F) (m : ℕ),
      (f (((t.val.1 / t.val.2 : Fˣ) : F) * x)).coeff m =
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (f x).coeff m := by
    intro t x m
    dsimp only [f]
    rw [cocycle_torusToBorel_conj φ T k j c hc_t t x]
    have hcoeff := symToPoly_borelCoeffRep_torusToBorel_coeff φ T k j t
      (c (unipotentToBorel T x)) m
    by_cases hm : m ≤ k
    · simpa only [hm, ↓reduceIte] using hcoeff
    · rw [hcoeff]
      simp only [hm, ↓reduceIte]
      have hzero : (symToPoly (E := E) k (c (unipotentToBorel T x))).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_le_of_lt (natDegree_symToPoly_le k _) (Nat.lt_of_not_le hm))
      rw [hzero, mul_zero]
  obtain ⟨P, hPdeg, hP⟩ := exists_eq_taylor_sub_of_forall_isResonance
    (φ := φ) (a := fun t : T => t.val.1) (d := fun t : T => t.val.2)
    (k := k) (j := j) hF hk hres f hd hf ht
  let v : Sym[E]^k(Fin 2 → E) :=
    (symPolyEquiv (E := E) k).symm
      ⟨P, Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hPdeg)⟩
  have hv : symToPoly (E := E) k v = P := by
    rw [symToPoly_apply]
    exact congrArg Subtype.val (LinearEquiv.apply_symm_apply (symPolyEquiv (E := E) k)
      ⟨P, Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hPdeg)⟩)
  refine ⟨v, fun x => ?_⟩
  apply symToPoly_injective k
  rw [map_sub, symToPoly_borelCoeffRep_unipotentToBorel, hv]
  exact hP x

/-- Vanishing of `H¹(B, Symᵏ ⊗ detʲ)` for a Borel subgroup under the resonance criterion. -/
theorem subsingleton_H1_borelCoeffRep (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k) :
    Subsingleton (H1 (Rep.of (borelCoeffRep φ T k j))) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : Fintype T := Fintype.ofFinite T
  let B := borelSubgroup T
  let A : Rep E B := Rep.of (borelCoeffRep φ T k j)
  let U : Subgroup B := (unipotentToBorel T).toMonoidHom.range
  have hinj : Function.Injective (groupCohomology.map U.subtype
      (𝟙 (Rep.res U.subtype A)) 1) :=
    injective_map_unipotent_range φ T k j
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  induction ξ using H1_induction_on with
  | h c =>
    change H1π A c = 0
    obtain ⟨c', hc't, hclass⟩ := torus_normalized_cocycle φ T k j c
    obtain ⟨v, hcU⟩ := exists_unipotent_coboundary φ hF T k j hk hres c' hc't
    have hres0 : (resNatTrans E U.subtype 1).app A (H1π A c') = 0 :=
      (resNatTrans_app_H1π_eq_zero_iff A c').2 <| by
        refine ⟨v, fun g hg => ?_⟩
        rcases hg with ⟨x, rfl⟩
        have hx : (unipotentToBorel T).toMonoidHom x =
            unipotentToBorel T x.toAdd := AddChar.toMonoidHom_apply _ x
        rw [hx]
        simpa [A, Rep.of_ρ] using (hcU x.toAdd).symm
    have hzero : groupCohomology.map U.subtype (𝟙 (Rep.res U.subtype A)) 1
        (H1π A c') = 0 := by
      rw [← resNatTrans_app]
      exact hres0
    have hc'0 : H1π A c' = 0 := hinj (by rw [hzero, map_zero])
    rw [← hclass, hc'0]

/-- If `B` is a Borel subgroup of `GL₂(F)` attached to `T`, `B ≤ G ≤ GL₂(F)` with
`p ∤ [G : B]`, `k < p`, and every resonance on `T` has Frobenius index `0` and monomial index
below `k`, then `H¹(G, Symᵏ(E²) ⊗ detʲ) = 0`. -/
theorem subsingleton_H1_of_borel_le (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (G : Subgroup (GL (Fin 2) F))
    (hB : borelSubgroup T ≤ G) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (hcop : Nat.Coprime ((borelSubgroup T).relIndex G) p) :
    Subsingleton (H1 (Rep.of ((gl2CoeffMapRep φ k j).comp G.subtype))) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : CharP F p := TauCeti.FiniteField.charP_of_natCard_eq_prime_pow hF
  have : CharP E p := charP_of_injective_ringHom φ.injective p
  let A : Rep E G := Rep.of ((gl2CoeffMapRep φ k j).comp G.subtype)
  let S : Subgroup G := (borelSubgroup T).subgroupOf G
  have hS : Function.Injective (groupCohomology.map S.subtype
      (𝟙 (Rep.res S.subtype A)) 1) := by
    refine TauCeti.groupCohomology.map_subtype_injective_of_coprime S (m := p) ?_ ?_ 1
    · intro a
      rw [← Nat.cast_smul_eq_nsmul E p a, CharP.cast_eq_zero, zero_smul]
    · exact hcop
  have hResSub : Subsingleton (H1 (Rep.res S.subtype A)) := by
    refine subsingleton_of_mulEquiv (e := (Subgroup.subgroupOfEquivOfLe hB).symm)
      (A := Rep.res S.subtype A) (B := Rep.of (borelCoeffRep φ T k j))
      (e' := LinearEquiv.refl E _) (n := 1) ?_ (subsingleton_H1_borelCoeffRep φ hF T k j hk hres)
    intro g
    have hcoe : ((G.subtype (S.subtype
        ((Subgroup.subgroupOfEquivOfLe hB).symm g)) : GL (Fin 2) F) =
        ((g : borelSubgroup T) : GL (Fin 2) F)) := by
      simp [Subgroup.subgroupOfEquivOfLe]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, LinearMap.id_apply,
      A, MonoidHom.comp_apply]
    rw [hcoe, borelCoeffRep_apply]
  constructor
  intro x y
  apply hS
  exact Subsingleton.elim _ _

omit [Fact p.Prime] in
/-- Resonance on the determinant-one diagonal torus agrees with resonance on `Fˣ` under the
identification `a ↦ (a, a⁻¹)`. -/
theorem isResonance_diagTorusSL2_iff {k : ℕ} {j : ℤ}
    (i : Fin (k + 1)) (s : Fin r) :
    IsResonance (fun t : diagTorusSL2 F => t.val.1) (fun t : diagTorusSL2 F => t.val.2)
      p k j i s ↔ IsResonance (id : Fˣ → Fˣ) (·⁻¹) p k j i s := by
  rw [isResonance_iff, isResonance_iff]
  constructor
  · intro h a
    let t : diagTorusSL2 F := ⟨(a, a⁻¹), by simp [mem_diagTorusSL2_iff]⟩
    simpa [t, _root_.inv_zpow] using h t
  · intro h t
    have ht : t.val.2 = t.val.1⁻¹ := by
      have hprod : t.val.1 * t.val.2 = 1 := (mem_diagTorusSL2_iff).1 t.property
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hprod)
    have hh := h t.val.1
    simpa [ht, _root_.inv_zpow] using hh

omit [Fact p.Prime] in
/-- For `p ≥ 5`, `k < p`, and not both `r = 1` and `k = p - 3`, every resonance on the
determinant-one torus has Frobenius index `0` and monomial index below `k`. -/
theorem eq_zero_and_lt_of_isResonance_diagTorusSL2 (hF : Nat.card F = p ^ r) (k : ℕ)
    (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : diagTorusSL2 F => t.val.1) (fun t : diagTorusSL2 F => t.val.2)
        p k 0 i s → s.val = 0 ∧ i.val < k := by
  intro i s h
  rw [isResonance_diagTorusSL2_iff] at h
  have h' := (isResonance_sl2_iff_of_lt hF hp hk 0 i s).1 h
  refine ⟨h'.1, ?_⟩
  rcases h'.2 with hk2 | ⟨hr, hk2⟩
  · have := i.isLt
    omega
  · have := i.isLt
    by_contra hge
    exact hnot ⟨hr, by omega⟩

/-- Borel `H¹` vanishing for the symmetric power `Symᵏ` on the determinant-one Borel subgroup
of `GL₂(F)`, for `p ≥ 5` and `k < p`, unless `r = 1` and `k = p - 3`. -/
theorem subsingleton_H1_borelCoeffRep_sl2 (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (k : ℕ) (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of (borelCoeffRep φ (diagTorusSL2 F) k 0))) :=
  subsingleton_H1_borelCoeffRep φ hF (diagTorusSL2 F) k 0 hk
    (eq_zero_and_lt_of_isResonance_diagTorusSL2 hF k hk hp hnot)

/-- Vanishing of `H¹(SL₂(F), Symᵏ)` for `p ≥ 5`, `k < p`, and either `r ≥ 2` or
`k ≠ p - 3`. -/
theorem subsingleton_H1_sl2_symPower (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (k : ℕ) (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of
      ((gl2CoeffMapRep φ k 0).comp
        (SpecialLinearGroup.toGL (n := Fin 2) (R := F))))) := by
  classical
  have hp' : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp'.ne_zero hF
  let T := diagTorusSL2 F
  let G := (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range
  have hB := borelSubgroup_diagTorusSL2_le_range_toGL (F := F)
  have hcop : Nat.Coprime ((borelSubgroup T).relIndex G) p := by
    simpa [T, G] using
      coprime_relIndex_borelSubgroup_diagTorusSL2_range_toGL (F := F) hF
  have hmain := subsingleton_H1_of_borel_le φ hF T G hB k 0 hk
    (eq_zero_and_lt_of_isResonance_diagTorusSL2 hF k hk hp hnot) hcop
  let e : SpecialLinearGroup (Fin 2) F ≃* G :=
    MonoidHom.ofInjective (f := SpecialLinearGroup.toGL (n := Fin 2) (R := F))
      SpecialLinearGroup.toGL_injective
  have hmain' : Subsingleton (H1 (Rep.of ((gl2CoeffMapRep φ k 0).comp G.subtype))) := hmain
  refine subsingleton_of_mulEquiv (e := e.symm)
    (A := Rep.of ((gl2CoeffMapRep φ k 0).comp
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F))))
    (B := Rep.of ((gl2CoeffMapRep φ k 0).comp G.subtype))
    (e' := LinearEquiv.refl E _) (n := 1) ?_ hmain'
  intro g
  have h : (SpecialLinearGroup.toGL (n := Fin 2) (R := F)) (e.symm g) = G.subtype g :=
    MonoidHom.apply_ofInjective_symm SpecialLinearGroup.toGL_injective g
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, LinearMap.id_apply,
    MonoidHom.comp_apply, h]

/-- Vanishing of `H¹(GL₂(F), Sym² ⊗ det⁻¹)` for `p ≥ 5`. -/
theorem subsingleton_H1_gl2_symTwoDetInv (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (hp : 5 ≤ p) :
    Subsingleton (H1 (Rep.of (gl2CoeffMapRep φ 2 (-1)))) := by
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
  have hcop := coprime_relIndex_borelSubgroup_top (F := F) hF
  have hmain := subsingleton_H1_of_borel_le φ hF (⊤ : Subgroup (Fˣ × Fˣ))
    (⊤ : Subgroup (GL (Fin 2) F)) le_top 2 (-1) hk hres hcop
  let e : (⊤ : Subgroup (GL (Fin 2) F)) ≃* GL (Fin 2) F := Subgroup.topEquiv
  have hmain' : Subsingleton (H1 (Rep.of ((gl2CoeffMapRep φ 2 (-1)).comp
      (⊤ : Subgroup (GL (Fin 2) F)).subtype))) := hmain
  refine subsingleton_of_mulEquiv (e := e)
    (A := Rep.of (gl2CoeffMapRep φ 2 (-1)))
    (B := Rep.of ((gl2CoeffMapRep φ 2 (-1)).comp
      (⊤ : Subgroup (GL (Fin 2) F)).subtype))
    (e' := LinearEquiv.refl E _) (n := 1) ?_ hmain'
  intro g
  have h : e g = (⊤ : Subgroup (GL (Fin 2) F)).subtype g := Subgroup.topEquiv_apply g
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, LinearMap.id_apply,
    MonoidHom.comp_apply, h]

end BorelH1

end TauCeti.GL2
