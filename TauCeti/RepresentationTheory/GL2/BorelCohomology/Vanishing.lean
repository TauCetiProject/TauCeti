/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.BorelCohomology.Basic
public import TauCeti.RepresentationTheory.GL2.BorelResonance
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.Algebra.Group.Prod
import TauCeti.GroupTheory.Index.Basic
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Evaluation

/-!
# Vanishing of Borel cohomology for symmetric powers

This module deduces vanishing of `H¹` of twisted symmetric powers from the resonance criterion
of `TauCeti.GL2.BorelResonance` and the cocycle computations in
`TauCeti.RepresentationTheory.GL2.BorelCohomology.Basic`.

## Main results

* `TauCeti.GL2.subsingleton_H1_borelCoeffRep`: `H¹(B, Symᵏ ⊗ detʲ) = 0` for a Borel
  subgroup `B` attached to a diagonal subtorus when every resonance has Frobenius index `0`
  and monomial index below `k`.
* `TauCeti.GL2.subsingleton_H1_of_borel_le`: `H¹(G, Symᵏ ⊗ detʲ) = 0` for `B ≤ G ≤ GL₂(F)` with
  `p ∤ [G : B]`.
* `TauCeti.GL2.subsingleton_H1_sl2_symPower`: `H¹(SL₂(F), Symᵏ) = 0` for `p ≥ 5`,
  `k < p`, unless `r = 1` and `k = p - 3`.
* `TauCeti.GL2.subsingleton_H1_gl2_symTwoDetInv`: `H¹(GL₂(F), Sym² ⊗ det⁻¹) = 0` for `p ≥ 5`.

The symmetric-power and adjoint-coefficient vanishing statements use the split-torus resonance
criterion from `TauCeti.GL2.BorelResonance`. For the cohomological application see
Clozel–Harris–Taylor (2008), proof of Corollary 2.5.4, and Darmon–Diamond–Taylor (2007),
Lemma 2.48.
-/

public section

open TauCeti Matrix Polynomial CategoryTheory
open _root_.groupCohomology TauCeti.groupCohomology
open scoped TensorProduct

namespace TauCeti.GL2

section BorelH1

universe u

variable {F E : Type u} [Field F] [Field E] {p r : ℕ} [Fact p.Prime]
/-- `torusToBorel` is multiplicative. -/
theorem torusToBorel_mul {T : Subgroup (Fˣ × Fˣ)} (t s : T) :
    torusToBorel (t * s) = torusToBorel t * torusToBorel s := by
  rw [← torusToBorelHom_apply (T := T) (t * s), map_mul, torusToBorelHom_apply,
    torusToBorelHom_apply]

/-- `torusToBorel` preserves inverses. -/
theorem torusToBorel_inv {T : Subgroup (Fˣ × Fˣ)} (t : T) :
    torusToBorel t⁻¹ = (torusToBorel t)⁻¹ := by
  have h := map_inv (torusToBorelHom T) t
  simpa only [torusToBorelHom_apply] using h

/-- Conjugation by the inverse diagonal element scales the unipotent parameter by `t₂ / t₁`. -/
theorem torus_conj_inv_unipotent {T : Subgroup (Fˣ × Fˣ)} (t : T) (x : F) :
    (torusToBorel t)⁻¹ * unipotentToBorel T x * torusToBorel t =
      unipotentToBorel T ((((t.val.2 / t.val.1 : Fˣ) : F)) * x) := by
  have h := torus_conj_unipotent (T := T) t⁻¹ x
  rw [torusToBorel_inv, inv_inv] at h
  have hparam : ((((t⁻¹).val.1 / (t⁻¹).val.2 : Fˣ) : F)) =
      (((t.val.2 / t.val.1 : Fˣ) : F)) := by
    simp [div_eq_mul_inv, mul_comm]
  rw [hparam] at h
  exact h

/-- A Borel one-cocycle vanishing on the torus is equivariant under conjugation on the unipotent
radical. -/
theorem cocycle_torus_conj (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j)))
    (hc_t : ∀ t : T, c (torusToBorel t) = 0) (t : T) (x : F) :
    c (unipotentToBorel T (((t.val.1 / t.val.2 : Fˣ) : F) * x)) =
      borelCoeffRep φ T k j (torusToBorel t) (c (unipotentToBorel T x)) := by
  have h := cocycles₁_map_inv_mul_mul c (torusToBorel t)⁻¹ (unipotentToBorel T x)
  have h_inv : (torusToBorel t)⁻¹ = torusToBorel t⁻¹ := by
    simpa only [torusToBorelHom_apply] using (map_inv (torusToBorelHom T) t).symm
  have hck : c (torusToBorel t)⁻¹ = 0 := by rw [h_inv, hc_t t⁻¹]
  have hconj : (torusToBorel t)⁻¹⁻¹ * unipotentToBorel T x * (torusToBorel t)⁻¹ =
      unipotentToBorel T (((t.val.1 / t.val.2 : Fˣ) : F) * x) := by
    rw [inv_inv]
    exact torus_conj_unipotent t x
  have h' : (borelCoeffRep φ T k j (torusToBorel t)⁻¹)
      (c (unipotentToBorel T (((t.val.1 / t.val.2 : Fˣ) : F) * x))) =
      c (unipotentToBorel T x) := by
    simpa only [Rep.of_ρ, hconj, hck, map_zero, neg_zero, zero_sub, zero_add] using h
  have hmul : (borelCoeffRep φ T k j (torusToBorel t)) *
      (borelCoeffRep φ T k j (torusToBorel t)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have h2 := congrArg (borelCoeffRep φ T k j (torusToBorel t)) h'
  rw [← mul_apply_eq_comp, hmul, one_apply_eq_self] at h2
  exact h2

/-- Under the resonance criterion, a torus-normalized Borel cocycle restricts on the unipotent
radical to a coboundary. -/
theorem exists_unipotent_coboundary (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j)))
    (hc_t : ∀ t : T, c (torusToBorel t) = 0) :
    ∃ v : Sym[E]^k(Fin 2 → E), ∀ x : F,
      c (unipotentToBorel T x) =
        borelCoeffRep φ T k j (unipotentToBorel T x) v - v := by
  let f : F → E[X] := fun x => symToPoly (E := E) k (c (unipotentToBorel T x))
  have hd : ∀ x, (f x).natDegree ≤ k := fun x => natDegree_symToPoly_le k _
  have hf : ∀ x y, f (x + y) = f x + Polynomial.taylor (φ x) (f y) := by
    intro x y
    dsimp only [f]
    rw [unipotentToBorel_add, cocycles₁_map_mul c]
    rw [map_add, symToPoly_borelCoeffRep_unipotent]
    rw [add_comm]
  have ht : ∀ (t : T) (x : F) (m : ℕ),
      (f (((t.val.1 / t.val.2 : Fˣ) : F) * x)).coeff m =
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (f x).coeff m := by
    intro t x m
    dsimp only [f]
    rw [cocycle_torus_conj φ T k j c hc_t t x]
    have hcoeff := symToPoly_borelCoeffRep_torus_coeff φ T k j t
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
  let v : Sym[E]^k(Fin 2 → E) := polyToSym k P
  have hv : symToPoly (E := E) k v = P := symToPoly_polyToSym k hPdeg
  refine ⟨v, fun x => ?_⟩
  apply symToPoly_injective k
  rw [map_sub, symToPoly_borelCoeffRep_unipotent, hv]
  exact hP x

/-- The difference between a coboundary and a cocycle evaluates at `g` as
`ρ g v - v - c g`. -/
private theorem d₀₁ToCocycles₁_sub_apply {G : Type u} [Group G]
    (A : Rep.{u, u, u} E G) (c : cocycles₁ A) (v : A) (g : G) :
    (d₀₁ToCocycles₁ A v - c) g = A.ρ g v - v - c g := by
  have hg : (d₀₁ToCocycles₁ A v - c) g = (d₀₁ToCocycles₁ A v) g - c g := by simp
  rw [hg, d₀₁ToCocycles₁_apply]

/-- The difference between the coboundary of a unipotent primitive and a torus-normalized
cocycle takes unipotent-invariant values on the diagonal torus. -/
private theorem cocycle_diff_torus_mem_invariant (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j)))
    (v : Sym[E]^k(Fin 2 → E))
    (hcU : ∀ x : F, c (unipotentToBorel T x) =
      borelCoeffRep φ T k j (unipotentToBorel T x) v - v) :
    ∀ t : T, (d₀₁ToCocycles₁ (Rep.of (borelCoeffRep φ T k j)) v - c)
      (torusToBorel t) ∈ unipotentInvariantSubmodule φ T k j := by
  classical
  let B := borelSubgroup T
  let A : Rep E B := Rep.of (borelCoeffRep φ T k j)
  let d : cocycles₁ A := d₀₁ToCocycles₁ A v - c
  have hd_u : ∀ x : F, d (unipotentToBorel T x) = 0 := by
    intro x
    have h := sub_d₀₁ToCocycles₁_apply_eq_zero (A := A) (c := c) (v := v)
      (g := unipotentToBorel T x) (by simpa [A, Rep.of_ρ] using (hcU x).symm)
    have hdg : -(d (unipotentToBorel T x)) =
        (c - d₀₁ToCocycles₁ A v) (unipotentToBorel T x) := by
      simp [d]
    exact neg_eq_zero.mp (hdg.trans h)
  intro t
  change d (torusToBorel t) ∈ unipotentInvariantSubmodule φ T k j
  rw [mem_unipotentInvariantSubmodule_iff]
  intro x
  have h := cocycles₁_map_inv_mul_mul d (torusToBorel t) (unipotentToBorel T x)
  have hconj : (torusToBorel t)⁻¹ * unipotentToBorel T x * torusToBorel t =
      unipotentToBorel T (((t.val.2 / t.val.1 : Fˣ) : F) * x) :=
    torus_conj_inv_unipotent t x
  have hh : (borelCoeffRep φ T k j (torusToBorel t))
      (d (unipotentToBorel T (((t.val.2 / t.val.1 : Fˣ) : F) * x))) =
      (borelCoeffRep φ T k j (unipotentToBorel T x)) (d (torusToBorel t)) -
        d (torusToBorel t) + d (unipotentToBorel T x) := by
    simpa only [Rep.of_ρ, hconj] using h
  have hhz := hd_u (((t.val.2 / t.val.1 : Fˣ) : F) * x)
  have hhu := hd_u x
  rw [hhz, map_zero, hhu, add_zero] at hh
  exact sub_eq_zero.mp hh.symm

/-- After solving the unipotent part by a primitive `v`, one can adjust `v` by a
unipotent-invariant vector so that it is also fixed by the diagonal torus, without changing
its coboundary on the unipotent radical. -/
theorem exists_unipotent_coboundary_torus_fixed (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j)))
    (hc_t : ∀ t : T, c (torusToBorel t) = 0)
    (v : Sym[E]^k(Fin 2 → E))
    (hcU : ∀ x : F, c (unipotentToBorel T x) =
      borelCoeffRep φ T k j (unipotentToBorel T x) v - v) :
    ∃ v1 : Sym[E]^k(Fin 2 → E),
      (∀ t : T, borelCoeffRep φ T k j (torusToBorel t) v1 - v1 = 0) ∧
      (∀ x : F, borelCoeffRep φ T k j (unipotentToBorel T x) v1 - v1 =
        c (unipotentToBorel T x)) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : Fintype T := Fintype.ofFinite T
  let B := borelSubgroup T
  let A : Rep E B := Rep.of (borelCoeffRep φ T k j)
  let d : cocycles₁ A := d₀₁ToCocycles₁ A v - c
  let AT : Rep E T := Rep.res (torusToBorelHom T) A
  let dT : cocycles₁ AT := mapCocycles₁ (torusToBorelHom T) (𝟙 AT) d
  have hdT_apply (t : T) : dT t = d (torusToBorel t) := by
    dsimp only [dT]
    rw [TauCeti.groupCohomology.mapCocycles₁_apply]
    simp [AT, torusToBorelHom_apply]
  have hcardT : IsUnit (Nat.card T : E) := isUnit_natCard_borelTorus φ hF T
  have hd_torus := cocycle_diff_torus_mem_invariant φ T k j c v hcU
  have hdT_mem : ∀ t : T, dT t ∈ unipotentInvariantSubmodule φ T k j := by
    intro t
    rw [hdT_apply]
    exact hd_torus t
  obtain ⟨z, hzW, hz⟩ := exists_sub_eq_of_isCocycle₁_of_mem AT.ρ hcardT
    (unipotentInvariantSubmodule φ T k j) (cocycles₁_map_mul dT) hdT_mem
  have hzT : ∀ t : T, (borelCoeffRep φ T k j (torusToBorel t)) z - z =
      (borelCoeffRep φ T k j (torusToBorel t)) v - v := by
    intro t
    have h := hz t
    have hdval : dT t = (borelCoeffRep φ T k j (torusToBorel t)) v - v := by
      rw [hdT_apply]
      simpa [d, A, Rep.of_ρ, hc_t t] using
        (d₀₁ToCocycles₁_sub_apply (A := A) c v (torusToBorel t))
    rw [hdval] at h
    simpa [AT, Rep.of_ρ, torusToBorelHom_apply] using h
  refine ⟨v - z, fun t => ?_, fun x => ?_⟩
  · have hz' := hzT t
    rw [map_sub]
    rw [show (borelCoeffRep φ T k j (torusToBorel t)) v -
          (borelCoeffRep φ T k j (torusToBorel t)) z - (v - z) =
        ((borelCoeffRep φ T k j (torusToBorel t)) v - v) -
          ((borelCoeffRep φ T k j (torusToBorel t)) z - z) by abel]
    rw [hz', sub_self]
  · have hzfix : (borelCoeffRep φ T k j (unipotentToBorel T x)) z = z :=
      (mem_unipotentInvariantSubmodule_iff.1 hzW) x
    rw [map_sub, hzfix, hcU x]
    abel

/-- A Borel one-cocycle vanishing on the diagonal torus and satisfying the resonance condition
on the unipotent radical is a coboundary. -/
theorem exists_coboundary_of_torus_normalized (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j)))
    (hc_t : ∀ t : T, c (torusToBorel t) = 0) :
    ∃ w : Sym[E]^k(Fin 2 → E), ∀ g : borelSubgroup T,
      borelCoeffRep φ T k j g w - w = c g := by
  obtain ⟨v, hcU⟩ := exists_unipotent_coboundary φ hF T k j hk hres c hc_t
  obtain ⟨v1, hv1T, hv1U⟩ :=
    exists_unipotent_coboundary_torus_fixed φ hF T k j c hc_t v hcU
  refine ⟨v1, fun g => ?_⟩
  obtain ⟨t, x, hg⟩ := exists_torus_mul_unipotent g
  rw [hg, cocycles₁_map_mul c (torusToBorel t) (unipotentToBorel T x), hc_t t, add_zero,
    ← hv1U x]
  have htu : borelCoeffRep φ T k j (torusToBorel t * unipotentToBorel T x) =
      (borelCoeffRep φ T k j (torusToBorel t)).comp
        (borelCoeffRep φ T k j (unipotentToBorel T x)) := by
    rw [map_mul]
    rfl
  rw [htu, LinearMap.comp_apply, map_sub]
  have hfix : (borelCoeffRep φ T k j (torusToBorel t)) v1 = v1 :=
    sub_eq_zero.mp (hv1T t)
  rw [hfix]

/-- Subtracting a torus-averaged primitive makes a Borel cocycle vanish on the diagonal
torus, without changing its cohomology class. -/
private theorem torus_normalized_cocycle (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j))) :
    ∃ c' : cocycles₁ (Rep.of (borelCoeffRep φ T k j)),
      (∀ t : T, c' (torusToBorel t) = 0) ∧
        H1π (Rep.of (borelCoeffRep φ T k j)) c' =
          H1π (Rep.of (borelCoeffRep φ T k j)) c := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : Fintype T := Fintype.ofFinite T
  let B := borelSubgroup T
  let M := Sym[E]^k(Fin 2 → E)
  let A : Rep E B := Rep.of (borelCoeffRep φ T k j)
  let AT : Rep E T := Rep.res (torusToBorelHom T) A
  let cT : cocycles₁ AT := mapCocycles₁ (torusToBorelHom T) (𝟙 AT) c
  have hcardT : IsUnit (Nat.card T : E) := isUnit_natCard_borelTorus φ hF T
  obtain ⟨v0, -, hv0⟩ := exists_sub_eq_of_isCocycle₁_of_mem AT.ρ hcardT ⊤
    (cocycles₁_map_mul cT) (fun _ => Submodule.mem_top)
  refine ⟨c - d₀₁ToCocycles₁ A v0, ?_, H1π_sub_d₀₁ToCocycles₁ c v0⟩
  intro t
  have hT : AT.ρ t v0 - v0 = cT t := hv0 t
  have hCT : (cT : T → M) t = c (torusToBorel t) := by
    dsimp only [cT]
    rw [TauCeti.groupCohomology.mapCocycles₁_apply]
    simp [AT, torusToBorelHom_apply]
  have hT' : borelCoeffRep φ T k j (torusToBorel t) v0 - v0 =
      c (torusToBorel t) := by
    simpa [A, AT, hCT, Rep.of_ρ, torusToBorelHom_apply] using hT
  change (c - d₀₁ToCocycles₁ A v0) (torusToBorel t) = 0
  have hcoord : (c - d₀₁ToCocycles₁ A v0) (torusToBorel t) =
      c (torusToBorel t) - (borelCoeffRep φ T k j (torusToBorel t) v0 - v0) := by
    have hg : (c - d₀₁ToCocycles₁ A v0) (torusToBorel t) =
        c (torusToBorel t) - (d₀₁ToCocycles₁ A v0) (torusToBorel t) := by
      simp
    have hd0 : (d₀₁ToCocycles₁ A v0) (torusToBorel t) =
        borelCoeffRep φ T k j (torusToBorel t) v0 - v0 := by
      simpa [A, Rep.of_ρ] using
        (d₀₁ToCocycles₁_apply (A := A) v0 (torusToBorel t))
    rw [hg, hd0]
  rw [hcoord]
  rw [hT', sub_self]
/-- Vanishing of `H¹(B, Symᵏ ⊗ detʲ)` for a Borel subgroup under the resonance criterion. -/
theorem subsingleton_H1_borelCoeffRep (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k) :
    Subsingleton (H1 (Rep.of (borelCoeffRep φ T k j))) := by
  classical
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  induction ξ using H1_induction_on with
  | h c =>
    let A : Rep E (borelSubgroup T) := Rep.of (borelCoeffRep φ T k j)
    change H1π A c = 0
    obtain ⟨c', hc't, hclass⟩ := torus_normalized_cocycle φ hF T k j c
    obtain ⟨w, hw⟩ := exists_coboundary_of_torus_normalized φ hF T k j hk hres c' hc't
    have hc'0 : H1π A c' = 0 := (H1π_eq_zero_iff_exists_forall c').2 ⟨w, hw⟩
    rw [← hclass, hc'0]

/-- If `B` is a Borel subgroup of `GL₂(F)` and `B ≤ G ≤ GL₂(F)` with `p ∤ [G : B]`, then
`H¹(G, Symᵏ(E²) ⊗ detʲ) = 0`. -/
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
  have : Finite F := Nat.finite_of_card_ne_zero
    (by rw [hF]; exact pow_ne_zero r hp.ne_zero)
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
    apply subsingleton_H1_of_mulEquiv
      (e := (Subgroup.subgroupOfEquivOfLe hB).symm)
      (ρ := borelCoeffRep φ T k j)
      (σ := (Rep.res S.subtype A).ρ)
    · intro b
      rw [borelCoeffRep_eq_comp]
      simp only [MonoidHom.comp_apply]
      congr 1
    · exact subsingleton_H1_borelCoeffRep φ hF T k j hk hres
  constructor
  intro x y
  apply hS
  exact Subsingleton.elim _ _

/-- The determinant-one diagonal torus `{(a, a⁻¹)}` of `GL₂(F)`. -/
def diagTorusSL2 (F : Type u) [Field F] : Subgroup (Fˣ × Fˣ) :=
  MonoidHom.ker ((MonoidHom.id Fˣ).coprod (MonoidHom.id Fˣ))

/-- The cardinality of the determinant-one diagonal torus is `#F - 1`. -/
theorem natCard_diagTorusSL2 :
    Nat.card (diagTorusSL2 F) = Nat.card F - 1 := by
  have hcongr : Nat.card (diagTorusSL2 F) =
      Nat.card (MonoidHom.mker ((MonoidHom.id Fˣ).coprod (MonoidHom.id Fˣ))) := rfl
  rw [hcongr, Nat.card_congr (MonoidHom.mkerCoprodIdEquiv (MonoidHom.id Fˣ)).symm.toEquiv,
    Nat.card_units]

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
    let t : diagTorusSL2 F := ⟨(a, a⁻¹), by simp [diagTorusSL2]⟩
    simpa [t, _root_.inv_zpow] using h t
  · intro h t
    have ht : t.val.2 = t.val.1⁻¹ := by
      have hprod : t.val.1 * t.val.2 = 1 := by
        simpa [diagTorusSL2] using t.property
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hprod)
    have hh := h t.val.1
    simpa [ht, _root_.inv_zpow] using hh

omit [Fact p.Prime] in
/-- For `p ≥ 5`, `k < p`, and `k ≠ p - 3` over the prime field, every resonance on the
determinant-one torus has Frobenius index `0` and monomial index below `k`. -/
theorem diagTorusSL2_hres (hF : Nat.card F = p ^ r) (k : ℕ) (hk : k < p)
    (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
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
of `GL₂(F)`. -/
theorem subsingleton_H1_borelCoeffRep_sl2 (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (k : ℕ) (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of (borelCoeffRep φ (diagTorusSL2 F) k 0))) :=
  subsingleton_H1_borelCoeffRep φ hF (diagTorusSL2 F) k 0 hk (diagTorusSL2_hres hF k hk hp hnot)

/-- The Borel subgroup attached to `T` is the product of `T` with the additive unipotent
coordinate. -/
noncomputable def borelSubgroupEquivProd (T : Subgroup (Fˣ × Fˣ)) :
    borelSubgroup T ≃ T × F := by
  rw [borelSubgroup_eq_map T]
  exact
    (Subgroup.equivMapOfInjective (T.comap (GL2Borel.diag (R := F)))
        (GL2Borel F).subtype (GL2Borel F).subtype_injective).symm.toEquiv.trans
      (((GL2Borel.equivProd (R := F)).subtypeEquiv
        (p := fun b : GL2Borel F => b ∈ T.comap (GL2Borel.diag (R := F)))
        (q := fun p : (Fˣ × Fˣ) × F => p.1 ∈ T)
        (fun b => by simp [Subgroup.mem_comap])).trans
        Equiv.prodSubtypeFstEquivSubtypeProd)

/-- The cardinality of the Borel subgroup attached to `T` is `#T · #F`. -/
theorem natCard_borelSubgroup (T : Subgroup (Fˣ × Fˣ)) :
    Nat.card (borelSubgroup T) = Nat.card T * Nat.card F := by
  rw [Nat.card_congr (borelSubgroupEquivProd T), Nat.card_prod]

/-- The determinant-one Borel subgroup is contained in the image of `SL₂(F)`. -/
theorem diagTorusSL2_le_toGL_range :
    borelSubgroup (diagTorusSL2 F) ≤
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range := by
  intro g hg
  obtain ⟨hb, hT⟩ := (mem_borelSubgroup_iff).1 hg
  rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]
  let b : GL2Borel F := ⟨g, hb⟩
  rw [GL2Borel.det_diag b]
  simpa [diagTorusSL2] using hT

/-- The relative index of the determinant-one Borel subgroup in `SL₂(F)` is `#F + 1`. -/
theorem relIndex_diagTorusSL2_toGL_range (hF : Nat.card F = p ^ r) :
    ((borelSubgroup (diagTorusSL2 F)).relIndex
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range) = Nat.card F + 1 := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : Fintype F := Fintype.ofFinite F
  let det : GL (Fin 2) F →* Fˣ := Matrix.GeneralLinearGroup.det
  have hB : borelSubgroup (diagTorusSL2 F) = GL2Borel F ⊓ det.ker := by
    ext g
    rw [mem_borelSubgroup_iff, Subgroup.mem_inf, MonoidHom.mem_ker]
    constructor
    · rintro ⟨hg, hT⟩
      refine ⟨hg, ?_⟩
      let b : GL2Borel F := ⟨g, hg⟩
      rw [GL2Borel.det_diag b]
      simpa [diagTorusSL2] using hT
    · rintro ⟨hg, hdet⟩
      refine ⟨hg, ?_⟩
      let b : GL2Borel F := ⟨g, hg⟩
      rw [GL2Borel.det_diag b] at hdet
      simpa [diagTorusSL2] using hdet
  have hsup : GL2Borel F ⊔ det.ker = ⊤ := by
    have h := Subgroup.comap_map_eq (f := det) (GL2Borel F)
    rw [GL2Borel.map_det, Subgroup.comap_top] at h
    exact h.symm
  have hnorm : GL2Borel F ≤ Subgroup.normalizer det.ker :=
    Subgroup.le_normalizer_of_normal
  rw [hB, SpecialLinearGroup.range_toGL_eq_ker_det, Subgroup.inf_relIndex_right,
    ← Subgroup.relIndex_sup_of_le_normalizer hnorm, hsup, Subgroup.relIndex_top_right,
    GL2Borel.index_eq, Nat.card_eq_fintype_card]

omit [Fact p.Prime] in
/-- For `r ≠ 0`, the number `p ^ r + 1` is prime to `p`. -/
theorem coprime_pow_add_one {p r : ℕ} (hr : r ≠ 0) :
    Nat.Coprime (p ^ r + 1) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have h : 1 + p ^ k * p = p ^ (k + 1) + 1 := by
    rw [pow_succ']
    ring
  rw [Nat.coprime_comm, ← h, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right p

/-- The relative index of the determinant-one Borel subgroup in `SL₂(F)` is prime to `p`. -/
theorem coprime_relIndex_diagTorusSL2_toGL_range (hF : Nat.card F = p ^ r) :
    Nat.Coprime ((borelSubgroup (diagTorusSL2 F)).relIndex
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range) p := by
  rw [relIndex_diagTorusSL2_toGL_range (p := p) (r := r) hF, hF]
  exact coprime_pow_add_one (TauCeti.ne_zero_of_natCard_eq_pow hF)

/-- Vanishing of `H¹(SL₂(F), Symᵏ)` for `p ≥ 5`, `k < p`, and either `r ≥ 2` or
`k ≠ p - 3`. -/
theorem subsingleton_H1_sl2_symPower (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (k : ℕ) (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of
      ((gl2CoeffMapRep φ k 0).comp
        (SpecialLinearGroup.toGL (n := Fin 2) (R := F))))) := by
  classical
  let T := diagTorusSL2 F
  let G := (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range
  have hB := diagTorusSL2_le_toGL_range (F := F)
  have hcop : Nat.Coprime ((borelSubgroup T).relIndex G) p := by
    simpa [T, G] using coprime_relIndex_diagTorusSL2_toGL_range (p := p) (r := r) (F := F) hF
  have hmain := subsingleton_H1_of_borel_le φ hF T G hB k 0 hk
    (diagTorusSL2_hres hF k hk hp hnot) hcop
  let e : SpecialLinearGroup (Fin 2) F ≃* G :=
    MonoidHom.ofInjective (f := SpecialLinearGroup.toGL (n := Fin 2) (R := F))
      SpecialLinearGroup.toGL_injective
  have hmain' : Subsingleton (H1 (Rep.of ((gl2CoeffMapRep φ k 0).comp G.subtype))) := hmain
  refine subsingleton_H1_of_mulEquiv (e := e.symm)
    (ρ := ((gl2CoeffMapRep φ k 0).comp G.subtype))
    (σ := ((gl2CoeffMapRep φ k 0).comp
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)))) ?_ hmain'
  intro g
  have h : (SpecialLinearGroup.toGL (n := Fin 2) (R := F)) (e.symm g) = G.subtype g :=
    MonoidHom.apply_ofInjective_symm SpecialLinearGroup.toGL_injective g
  simp only [MonoidHom.comp_apply]
  rw [h]

/-- The Borel subgroup attached to the full diagonal torus is `GL₂Borel`. -/
theorem borelSubgroup_top :
    borelSubgroup (⊤ : Subgroup (Fˣ × Fˣ)) = GL2Borel F := by
  ext g
  rw [mem_borelSubgroup_iff]
  constructor
  · rintro ⟨hg, -⟩
    exact hg
  · intro hg
    exact ⟨hg, Subgroup.mem_top _⟩

/-- The relative index of the full Borel subgroup in `GL₂(F)` is prime to `p`. -/
theorem coprime_relIndex_borelSubgroup_top (hF : Nat.card F = p ^ r) :
    Nat.Coprime ((borelSubgroup (⊤ : Subgroup (Fˣ × Fˣ))).relIndex
      (⊤ : Subgroup (GL (Fin 2) F))) p := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have : Fintype F := Fintype.ofFinite F
  have hr0 : r ≠ 0 := TauCeti.ne_zero_of_natCard_eq_pow hF
  rw [Subgroup.relIndex_top_right, borelSubgroup_top, GL2Borel.index_eq,
    ← Nat.card_eq_fintype_card, hF]
  exact coprime_pow_add_one hr0

/-- Vanishing of `H¹(GL₂(F), Sym² ⊗ det⁻¹)` for `p ≥ 5`. -/
theorem subsingleton_H1_gl2_symTwoDetInv (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (hp : 5 ≤ p) :
    Subsingleton (H1 (Rep.of (gl2CoeffMapRep φ 2 (-1)))) := by
  classical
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
  have hcop := coprime_relIndex_borelSubgroup_top (p := p) (r := r) (F := F) hF
  have hmain := subsingleton_H1_of_borel_le φ hF (⊤ : Subgroup (Fˣ × Fˣ))
    (⊤ : Subgroup (GL (Fin 2) F)) le_top 2 (-1) hk hres hcop
  let e : (⊤ : Subgroup (GL (Fin 2) F)) ≃* GL (Fin 2) F := Subgroup.topEquiv
  refine subsingleton_H1_of_mulEquiv (e := e)
    (ρ := ((gl2CoeffMapRep φ 2 (-1)).comp
      (⊤ : Subgroup (GL (Fin 2) F)).subtype))
    (σ := gl2CoeffMapRep φ 2 (-1)) ?_ hmain
  intro g
  have h : e g = (⊤ : Subgroup (GL (Fin 2) F)).subtype g := rfl
  simp only [MonoidHom.comp_apply]
  rw [h]

end BorelH1

end TauCeti.GL2
