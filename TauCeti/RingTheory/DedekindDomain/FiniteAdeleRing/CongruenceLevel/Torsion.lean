/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.Algebra.Algebra.NatCast

/-!
# Principal congruence levels fix torsion

For a Dedekind domain `R` with fraction field `K` and `a ≠ 0` in `R`, the principal congruence
level `K(a) = IsDedekindDomain.FiniteAdeleRing.principalLevel K ι (Ideal.span {a})` of
`GL_n(𝔸_f)` consists of the integral matrices `g` (in `GL_n(Ô)`) that move every vector `y` with
`a y` integral by an integral vector: `g` acts trivially on the `a`-torsion of `(𝔸_f / Ô)ⁿ`.
Testing on the vectors `a⁻¹ e_j` shows that `g - 1` has entries in `a Ô`.

The level of a frame change is read off from injective maps on torsion. Let `g, h ∈ GL_n(𝔸_f)` and
let `T`, `T'` be injective additive maps from `(𝔸_f / Ô)ⁿ` with `T [y]_g = T' [y]_h` for every
`y ∈ Kⁿ`. Then `T` of the class of `u ∈ 𝔸_fⁿ` is `T'` of the class of `h⁻¹ g u`, as the vectors
`g⁻¹ y` are dense and the classes are locally constant. Hence `h⁻¹ g ∈ GL_n(Ô)`, and if `T` and
`T'` agree on the `a`-torsion, then `h⁻¹ g ∈ K(a)`. Conversely, if `h⁻¹ g ∈ K(a)`, then
`[y]_h = [y]_g` whenever `[y]_g` is killed by `a`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_span_singleton_iff`: `g ∈ K(a)` exactly
  when `g ∈ GL_n(Ô)` and `g y - y` is integral whenever `a y` is.
* `Matrix.GeneralLinearGroup.map_mk_comp_eq_map_mk_comp_mulVec`: `T` of the class of `u` is `T'`
  of the class of `h⁻¹ g u`.
* `Matrix.GeneralLinearGroup.inv_mul_mem_range_integralGL`: `h⁻¹ g ∈ GL_n(Ô)`.
* `Matrix.GeneralLinearGroup.inv_mul_mem_principalLevel`: `h⁻¹ g ∈ K(a)` when `T` and `T'` agree
  on the `a`-torsion.
* `Matrix.GeneralLinearGroup.torsionClass_eq_of_inv_mul_mem_principalLevel`: if `h⁻¹ g ∈ K(a)`,
  then `[y]_h = [y]_g` for the classes `[y]_g` killed by `a`.

## Provenance

Adapted from `New.Variety.mem_levelGU_of_torsionClass_mulVec_eq`,
`New.Variety.torsionClass_mulVec_eq_of_mem_levelGU`,
`New.ThetaObject.TorusModel.mem_intGL_of_torsionPoint_eq` and the step `h_level` of
`New.ThetaObject.TorusModel.exists_mem_levelGU_of_comp_toFamily_eq` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The principal level of `a` fixes the `a`-torsion.** For `a ≠ 0` in `R`, a matrix
`g ∈ GL_n(𝔸_f)` lies in `K(a)` exactly when it lies in `GL_n(Ô)` and `g y - y` is integral for
every `y` with `a y` integral. -/
theorem mem_principalLevel_span_singleton_iff {a : R} (ha : a ≠ 0) {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι (Ideal.span {a}) ↔ g ∈ (integralGL K ι).range ∧
      ∀ y : ι → 𝔸ᶠ[R, K], (∀ j, algebraMap R 𝔸ᶠ[R, K] a * y j ∈ integralAdeles R K) →
        ∀ i, ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i ∈ integralAdeles R K := by
  rw [mem_principalLevel_iff, mem_range_integralGL_iff, completedIdeal_span_singleton]
  have hdiff (y : ι → 𝔸ᶠ[R, K]) (i : ι) : ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i =
      ∑ j, ((g : Matrix ι ι 𝔸ᶠ[R, K]) i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) * y j := by
    change _ = ((g - 1 : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i
    rw [sub_mulVec, one_mulVec]
    rfl
  constructor
  · rintro ⟨hg, hginv, hcong⟩
    refine ⟨⟨hg, hginv⟩, fun y hy i ↦ ?_⟩
    rw [hdiff]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hcong i j)
    have hc' : (g : Matrix ι ι 𝔸ᶠ[R, K]) i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j =
        (c : 𝔸ᶠ[R, K]) * algebraMap R 𝔸ᶠ[R, K] a := by
      have := congrArg Subtype.val hc
      simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap] at this
      rw [this]
      rcases eq_or_ne i j with rfl | hij <;> simp [one_apply_eq, one_apply_ne, *]
    rw [hc', mul_assoc]
    exact Subalgebra.mul_mem _ c.prop (hy j)
  · rintro ⟨⟨hg, hginv⟩, hfix⟩
    refine ⟨hg, hginv, fun i j ↦ ?_⟩
    have hinv := TauCeti.algebraMap_mul_algebraMap_inv (A := 𝔸ᶠ[R, K])
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha)
    have h1 := hfix (Pi.single j (algebraMap K 𝔸ᶠ[R, K] (algebraMap R K a)⁻¹)) (fun k ↦ by
      by_cases hk : k = j
      · subst hk
        rw [Pi.single_eq_same, hinv]
        exact Subalgebra.one_mem _
      · simp [hk]) i
    rw [hdiff] at h1
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, h1⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap]
    rw [mul_assoc, mul_comm (algebraMap K 𝔸ᶠ[R, K] _), hinv, mul_one]
    rcases eq_or_ne i j with rfl | hij <;> simp [one_apply_eq, one_apply_ne, *]

end IsDedekindDomain.FiniteAdeleRing

section TorsionMaps

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [AddZeroClass G]

namespace Matrix.GeneralLinearGroup

variable {g h : GL n (FiniteAdeleRing R K)} {T T' : (n → AdeleQuotient R K) →+ G}

/-- Let `T`, `T'` be additive maps from `(𝔸_f / Ô)ⁿ` with `T'` injective and `T [y]_g = T' [y]_h`
for every `y ∈ Kⁿ`. Then `T` of the class of any `u ∈ 𝔸_fⁿ` is `T'` of the class of `h⁻¹ g u`. -/
theorem map_mk_comp_eq_map_mk_comp_mulVec (hT' : Function.Injective T')
    (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y))
    (u : n → FiniteAdeleRing R K) :
    T (Submodule.Quotient.mk ∘ u) =
      T' (Submodule.Quotient.mk ∘ ((↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u)) := by
  obtain ⟨y₀, hy₀⟩ := g.torsionClass_surjective (Submodule.Quotient.mk ∘ u)
  -- the vectors in the class of `u` are sent by `h⁻¹ g` into the class `[y₀]_h`
  set v : n → FiniteAdeleRing R K :=
    (↑h⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y₀ j)
  have hP : IsClosed {u' : n → FiniteAdeleRing R K | ∀ i,
      ((↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u') i - v i ∈ integralAdeles R K} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (isClosed_integralAdeles R K).preimage
      (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).sub
        continuous_const)
  have hk (w : n → FiniteAdeleRing R K) :
      (↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ
        ((↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ w) = (↑h⁻¹ : Matrix n n _) *ᵥ w := by
    rw [mulVec_mulVec, Units.val_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]
  have hmem := mem_of_forall_torsionClass_mem g (S := {Submodule.Quotient.mk ∘ u}) hP
    (fun y hy ↦ fun i ↦ by
      have h1 : h.torsionClass y = h.torsionClass y₀ :=
        hT' ((hgh y).symm.trans (by rw [hy, ← hy₀, hgh]))
      have h2 := congrFun h1 i
      rw [torsionClass_apply, torsionClass_apply, Submodule.Quotient.eq] at h2
      rw [hk]
      exact h2) rfl
  have hcls : Submodule.Quotient.mk ∘ ((↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u) =
      h.torsionClass y₀ :=
    funext fun i ↦ by
      rw [torsionClass_apply]
      exact (Submodule.Quotient.eq _).2 (hmem i)
  rw [hcls, ← hgh, hy₀]

/-- Let `T`, `T'` be injective additive maps from `(𝔸_f / Ô)ⁿ` with `T [y]_g = T' [y]_h` for
every `y ∈ Kⁿ`. Then `h⁻¹ g` lies in `GL_n(Ô)`. -/
theorem inv_mul_mem_range_integralGL (hT : Function.Injective T) (hT' : Function.Injective T')
    (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y)) :
    h⁻¹ * g ∈ (integralGL K n).range := by
  -- `k` sends integral vectors to integral vectors when `T [y]_g = T' [y]_h`
  have key {g h : GL n (FiniteAdeleRing R K)} {T T' : (n → AdeleQuotient R K) →+ G}
      (hT' : Function.Injective T')
      (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y)) (i j : n) :
      (↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) i j ∈ integralAdeles R K := by
    have h0 := map_mk_comp_eq_map_mk_comp_mulVec hT' hgh (Pi.single j 1)
    have hu : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘
        (Pi.single j 1 : n → FiniteAdeleRing R K) = 0 := by
      funext l
      simp only [Function.comp_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
      by_cases hl : l = j
      · subst hl; simp
      · simp [hl]
    rw [hu, map_zero, eq_comm, ← map_zero T', hT'.eq_iff] at h0
    simpa [Submodule.Quotient.mk_eq_zero] using congrFun h0 i
  refine mem_range_integralGL_iff.2 ⟨key hT' hgh, fun i j ↦ ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]
  exact key hT (fun y ↦ (hgh y).symm) i j

/-- **Levels from torsion.** Let `T`, `T'` be injective additive maps from `(𝔸_f / Ô)ⁿ` with
`T [y]_g = T' [y]_h` for every `y ∈ Kⁿ`, and let `a ≠ 0` in `R`. If `T` and `T'` agree on the
classes killed by `a`, then `h⁻¹ g` lies in the principal congruence level `K(a)`. -/
theorem inv_mul_mem_principalLevel (hT : Function.Injective T) (hT' : Function.Injective T')
    (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y)) {a : R} (ha : a ≠ 0)
    (hTa : ∀ s, a • s = 0 → T s = T' s) :
    h⁻¹ * g ∈ principalLevel K n (Ideal.span {a}) := by
  refine (mem_principalLevel_span_singleton_iff ha).2
    ⟨inv_mul_mem_range_integralGL hT hT' hgh, fun u hu i ↦ ?_⟩
  have hs : a • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘ u) =
      0 := by
    funext j
    rw [Pi.smul_apply, Function.comp_apply, ← Submodule.Quotient.mk_smul, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
    exact hu j
  have h0 := (map_mk_comp_eq_map_mk_comp_mulVec hT' hgh u).symm.trans (hTa _ hs)
  exact (Submodule.Quotient.eq _).1 (congrFun (hT' h0) i)

/-- **Levels fix torsion classes.** If `h⁻¹ g` lies in the principal congruence level `K(a)`,
`a ≠ 0`, then `[y]_h = [y]_g` for every `y ∈ Kⁿ` whose class `[y]_g` is killed by `a`. -/
theorem torsionClass_eq_of_inv_mul_mem_principalLevel {a : R} (ha : a ≠ 0)
    (hk : h⁻¹ * g ∈ principalLevel K n (Ideal.span {a})) {y : n → K}
    (hy : a • g.torsionClass y = 0) : h.torsionClass y = g.torsionClass y := by
  set u : n → FiniteAdeleRing R K :=
    (↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y j)
  have hu (j : n) : algebraMap R (FiniteAdeleRing R K) a * u j ∈ integralAdeles R K := by
    have h1 := congrFun hy j
    rw [Pi.smul_apply, torsionClass_apply, ← Submodule.Quotient.mk_smul, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at h1
    exact h1
  have hfix := ((mem_principalLevel_span_singleton_iff ha).1 hk).2 u hu
  funext i
  have hhu : (↑h⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ (fun j ↦ algebraMap K _ (y j)) =
      (↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u := by
    rw [mulVec_mulVec, Units.val_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]
  rw [torsionClass_apply, torsionClass_apply, hhu]
  exact (Submodule.Quotient.eq _).2 (hfix i)

end Matrix.GeneralLinearGroup

end TorsionMaps
