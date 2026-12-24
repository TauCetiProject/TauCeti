/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.AlgebraTower
import TauCeti.RingTheory.Length.SMulTop

/-!
# Rank double-counting and cup-exponent defect bounds

This file proves the module-theoretic bounds underlying Bloch–Kato crystalline cocycle rank and
defect estimates:

* `TauCeti.finrank_eq_add_sum_countP_of_orbit_compat`: in a ring extension `R → O` with
  `StrongRankCondition` and `O` free over `R`, if `Z` and `M` are free `O`-modules whose
  `R`-ranks satisfy
  `finrank R Z = finrank R M + m * (∑ φ, K φ).countP p` and a group `G` acts compatibly on
  families of multisets `K : Φ_O → Multiset α` (of cardinality `finrank R O`) and
  `J : Φ_E → Multiset α` (of cardinality `m`), then
  `finrank O Z = finrank O M + ∑ σ, (J σ).countP p`.
* `TauCeti.length_quotient_span_pow_le`: for any element `a` of a commutative ring `O` and `k : ℕ`,
  `Module.length O (O ⧸ Ideal.span {a ^ k}) ≤ k * Module.length O (O ⧸ Ideal.span {a})`.
* `TauCeti.length_quotient_le_finrank_mul_length_quotient_ideal`: for a finite free `O`-module `Z`,
  an ideal `I : Ideal O`, and a submodule `Q ≤ Z` containing `I • ⊤`,
  `Module.length O (Z ⧸ Q) ≤ Module.finrank O Z * Module.length O (O ⧸ I)`.
* `TauCeti.length_quotient_le_of_finrank_le_and_span_pow_smul_le`: combining the rank bound
  `finrank O Z ≤ 2 * (m * finrank O M)` (from `finrank R Z = finrank R M + m * negJumps` with
  `negJumps ≤ finrank R M` and `0 < m`) with `Ideal.span {a ^ k} • ⊤ ≤ Q`,
  `Module.length O (Z ⧸ Q) ≤`
  `(m * (Module.finrank O M * (2 * k)) : ℕ) * Module.length O (O ⧸ Ideal.span {a})`.

## Provenance

Adapted from `New.Selmer.finrank_crysCocycles_eq_add_neg_jumps` and
`New.Selmer.normLength_dualDefect_le_of_hasCupExponent` in
`grh/src/New/Congruences/LocalLoss/CrystallineCocycles.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `ℤ_ℓ → O` and `crysCocycles` to
arbitrary finite-free extensions `R → O` of commutative rings and finite free `O`-modules.
-/

public section

open Module Submodule

namespace TauCeti

section RankDoubleCounting

/-- **Double-counting rank formula over an extension `R → O`.** Let `R → O` be an extension
of commutative rings with `StrongRankCondition` and `O` free over `R`, and let `M`, `Z` be
free `O`-modules. Suppose a group `G` maps into finite types `Φ_O` (of cardinality
`finrank R O`) and `Φ_E` (of cardinality `m`) via `coeffEmb` and `placeEmb`, with sections `s`, `r`
inducing bijections on `Φ_O` and `Φ_E` under left and right multiplication in `G`, and multiset
families `K : Φ_O → Multiset α`, `J : Φ_E → Multiset α` satisfying
`K (coeffEmb g) = J (placeEmb g)`. If
`finrank R Z = finrank R M + m * (∑ φ, K φ).countP p`, then
`finrank O Z = finrank O M + ∑ σ, (J σ).countP p`. -/
theorem finrank_eq_add_sum_countP_of_orbit_compat
    {R O M Z G Φ_O Φ_E α : Type*} [CommRing R] [CommRing O] [Algebra R O]
    [StrongRankCondition R] [StrongRankCondition O] [Module.Free R O]
    [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower R O M]
    [Module.Free O M]
    [AddCommGroup Z] [Module R Z] [Module O Z] [IsScalarTower R O Z]
    [Module.Free O Z]
    [Group G] [Fintype Φ_O] [Fintype Φ_E]
    (hcard_O : Fintype.card Φ_O = Module.finrank R O)
    {coeffEmb : G → Φ_O} {placeEmb : G → Φ_E}
    {s : Φ_O → G} {r : Φ_E → G}
    (hs_bij : ∀ g : G, Function.Bijective fun φ : Φ_O ↦ coeffEmb (g * s φ))
    (hr_bij : ∀ g : G, Function.Bijective fun σ : Φ_E ↦ placeEmb (r σ * g))
    {K : Φ_O → Multiset α} {J : Φ_E → Multiset α}
    (hKJ : ∀ g : G, K (coeffEmb g) = J (placeEmb g))
    (p : α → Prop) [DecidablePred p]
    (hZ : Module.finrank R Z =
      Module.finrank R M + Fintype.card Φ_E * (∑ φ : Φ_O, K φ).countP p) :
    Module.finrank O Z = Module.finrank O M + ∑ σ : Φ_E, (J σ).countP p := by
  have hO_pos : 0 < Module.finrank R O := hcard_O ▸ Fintype.card_pos_iff.2 ⟨coeffEmb 1⟩
  have hsum_K (g : G) : ∑ φ : Φ_O, K (coeffEmb (g * s φ)) = ∑ φ : Φ_O, K φ :=
    (hs_bij g).sum_comp K
  have hsum_J (g : G) : ∑ σ : Φ_E, J (placeEmb (r σ * g)) = ∑ σ : Φ_E, J σ :=
    (hr_bij g).sum_comp J
  have hdouble : Fintype.card Φ_E • ∑ φ : Φ_O, K φ =
      Module.finrank R O • ∑ σ : Φ_E, J σ := by
    calc Fintype.card Φ_E • ∑ φ : Φ_O, K φ
      _ = ∑ σ : Φ_E, ∑ φ : Φ_O, K (coeffEmb (r σ * s φ)) := by
          simp only [hsum_K, Finset.sum_const, Finset.card_univ]
      _ = ∑ φ : Φ_O, ∑ σ : Φ_E, K (coeffEmb (r σ * s φ)) := Finset.sum_comm
      _ = ∑ φ : Φ_O, ∑ σ : Φ_E, J (placeEmb (r σ * s φ)) := by
          simp only [hKJ]
      _ = Module.finrank R O • ∑ σ : Φ_E, J σ := by
          simp only [hsum_J, Finset.sum_const, Finset.card_univ, hcard_O]
  have hcount : Fintype.card Φ_E * (∑ φ : Φ_O, K φ).countP p =
      Module.finrank R O * ∑ σ : Φ_E, (J σ).countP p := by
    have h := congrArg (Multiset.countP p) hdouble
    simpa only [← Multiset.coe_countPAddMonoidHom, map_nsmul, map_sum, smul_eq_mul] using h
  refine Nat.mul_left_cancel hO_pos ?_
  rw [mul_add, Module.finrank_mul_finrank R O Z, Module.finrank_mul_finrank R O M, hZ, hcount]

end RankDoubleCounting

section LengthDefectBounds

variable {O : Type*} [CommRing O]

/-- The length of `O ⧸ (a ^ k)` is at most `k` times the length of `O ⧸ (a)`. -/
theorem length_quotient_span_pow_le (a : O) (k : ℕ) :
    Module.length O (O ⧸ Ideal.span {a ^ k}) ≤ k * Module.length O (O ⧸ Ideal.span {a}) := by
  induction k with
  | zero =>
    have htop : Ideal.span {(a : O) ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    rw [htop, Nat.cast_zero, zero_mul]
    have : Subsingleton (O ⧸ (⊤ : Ideal O)) := Submodule.Quotient.subsingleton_iff.2 rfl
    simp
  | succ k ih =>
    have hmul : Ideal.span {a ^ (k + 1)} = Ideal.span {a} • Ideal.span {a ^ k} := by
      rw [pow_succ', smul_eq_mul, Ideal.span_singleton_mul_span_singleton]
    rw [hmul, length_quotient_smul_eq_length_quotient_smul_top_add, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((k : ℕ∞) * _)]
    refine add_le_add ?_ ih
    let g : O →ₗ[O] Ideal.span {a ^ k} :=
      { toFun := fun x ↦ ⟨x * a ^ k, Ideal.mem_span_singleton.2 ⟨x, mul_comm _ _⟩⟩
        map_add' := fun x y ↦ by ext; simp [add_mul]
        map_smul' := fun r x ↦ by ext; simp [smul_eq_mul, mul_assoc] }
    let f : O →ₗ[O] ↥(Ideal.span {a ^ k}) ⧸
        Ideal.span {a} • (⊤ : Submodule O (Ideal.span {a ^ k})) :=
      (Submodule.mkQ _).comp g
    have hker : Ideal.span {a} ≤ LinearMap.ker f := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hx
      have heq : g (a * r) = a • g r := by
        ext
        simp [g, mul_assoc]
      rw [heq]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) trivial
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hy
      refine ⟨r, ?_⟩
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, g, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      ext
      exact mul_comm r (a ^ k)
    exact Module.length_le_of_surjective (Submodule.liftQ _ f hker)
      (fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨Submodule.Quotient.mk x, hx⟩)

/-- For a finite free `O`-module `Z`, an ideal `I : Ideal O`, and a submodule `Q ≤ Z` containing
`I • ⊤`, the length of `Z ⧸ Q` is at most `Module.finrank O Z * Module.length O (O ⧸ I)`. -/
theorem length_quotient_le_finrank_mul_length_quotient_ideal
    {Z : Type*} [AddCommGroup Z] [Module O Z] [Module.Free O Z] [Module.Finite O Z]
    (I : Ideal O) {Q : Submodule O Z} (hQ : I • (⊤ : Submodule O Z) ≤ Q) :
    Module.length O (Z ⧸ Q) ≤ Module.finrank O Z * Module.length O (O ⧸ I) := by
  nontriviality O using Module.subsingleton O Z
  have hfac : Module.length O (Z ⧸ Q) ≤ Module.length O (Z ⧸ I • (⊤ : Submodule O Z)) :=
    Module.length_le_of_surjective (Submodule.factor hQ) (Submodule.factor_surjective hQ)
  let b := Module.Free.chooseBasis O Z
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex O Z) = Module.finrank O Z := by
    rw [Module.finrank_eq_card_chooseBasisIndex]
  have hcongr : Module.length O (Z ⧸ I • (⊤ : Submodule O Z)) =
      Module.length O ((Module.Free.ChooseBasisIndex O Z → O) ⧸ I • ⊤) :=
    length_quotient_smul_top_congr b.equivFun I
  have hpi : Module.length O ((Module.Free.ChooseBasisIndex O Z → O) ⧸ I • ⊤) =
      ∑ _ : Module.Free.ChooseBasisIndex O Z, Module.length O (O ⧸ I • (⊤ : Submodule O O)) :=
    length_pi_quotient_smul_top I
  have hI : I • (⊤ : Submodule O O) = I := by simp [smul_eq_mul]
  rw [hcongr, hpi, hI, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hfac
  exact hfac

/-- **Cup-exponent defect bound.** In an extension `R → O` of commutative rings with
`StrongRankCondition` and `O` free over `R` and `0 < finrank R O`, let `M` be a free
`O`-module and `Z` a finite free `O`-module with `finrank R Z = finrank R M + m * negJumps`
for `0 < m` and `negJumps ≤ finrank R M`. If `Ideal.span {a ^ k} • ⊤ ≤ Q` for a submodule
`Q ≤ Z`, then
`Module.length O (Z ⧸ Q) ≤`
`(m * (Module.finrank O M * (2 * k)) : ℕ) * Module.length O (O ⧸ Ideal.span {a})`. -/
theorem length_quotient_le_of_finrank_le_and_span_pow_smul_le
    {R M Z : Type*} [CommRing R] [Algebra R O]
    [StrongRankCondition R] [StrongRankCondition O] [Module.Free R O]
    [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower R O M]
    [Module.Free O M]
    [AddCommGroup Z] [Module R Z] [Module O Z] [IsScalarTower R O Z]
    [Module.Free O Z] [Module.Finite O Z]
    (hO_pos : 0 < Module.finrank R O)
    {m negJumps : ℕ} (hm : 0 < m) (hneg : negJumps ≤ Module.finrank R M)
    (hZ : Module.finrank R Z = Module.finrank R M + m * negJumps)
    {a : O} {k : ℕ} {Q : Submodule O Z}
    (hQ : Ideal.span {a ^ k} • (⊤ : Submodule O Z) ≤ Q) :
    Module.length O (Z ⧸ Q) ≤
      (m * (Module.finrank O M * (2 * k)) : ℕ) * Module.length O (O ⧸ Ideal.span {a}) := by
  have hrankR : Module.finrank R Z ≤ 2 * (m * Module.finrank R M) := by
    have h1 : Module.finrank R M ≤ m * Module.finrank R M := Nat.le_mul_of_pos_left _ hm
    have h2 : m * negJumps ≤ m * Module.finrank R M := Nat.mul_le_mul_left m hneg
    omega
  have hrankO : Module.finrank O Z ≤ 2 * (m * Module.finrank O M) := by
    rw [← Module.finrank_mul_finrank R O Z, ← Module.finrank_mul_finrank R O M] at hrankR
    have hmul : Module.finrank R O * Module.finrank O Z ≤
        Module.finrank R O * (2 * (m * Module.finrank O M)) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul hO_pos
  calc Module.length O (Z ⧸ Q)
    _ ≤ Module.finrank O Z * Module.length O (O ⧸ Ideal.span {a ^ k}) :=
        length_quotient_le_finrank_mul_length_quotient_ideal (Ideal.span {a ^ k}) hQ
    _ ≤ (2 * (m * Module.finrank O M) : ℕ) * (k * Module.length O (O ⧸ Ideal.span {a})) :=
        mul_le_mul' (Nat.cast_le.2 hrankO) (length_quotient_span_pow_le a k)
    _ = (m * (Module.finrank O M * (2 * k)) : ℕ) * Module.length O (O ⧸ Ideal.span {a}) := by
        rw [← mul_assoc]
        congr 1
        norm_cast
        ring

end LengthDefectBounds

end TauCeti
