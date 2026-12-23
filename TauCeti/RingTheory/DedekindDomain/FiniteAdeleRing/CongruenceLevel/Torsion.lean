/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Principal congruence levels fix torsion

For a Dedekind domain `R` with fraction field `K` and a nonzero ideal `N` of `R`, the principal
congruence level `K(N) = IsDedekindDomain.FiniteAdeleRing.principalLevel K ι N` of `GL_n(𝔸_f)`
consists of the integral matrices `g` (in `GL_n(Ô)`) that move every vector `y` with `N y`
integral by an integral vector: `g` acts trivially on the `N`-torsion of `(𝔸_f / Ô)ⁿ`. This rests
on a description of the completed ideal `NÔ`: an element `c` of `Ô` lies in `NÔ` exactly when
`c y` is integral for every adele `y` with `N y` integral. One direction expands `c` in the
generators of `NÔ`; the other writes `1 = ∑ bₖ xₖ` with `bₖ ∈ N` and `xₖ N ⊆ R`, from the inverse
of `N` in the fractional ideals of a Dedekind domain.

The level of a frame change is read off from injective maps on torsion. Let `g, h ∈ GL_n(𝔸_f)` and
let `T`, `T'` be injective maps from `(𝔸_f / Ô)ⁿ` with `T [y]_g = T' [y]_h` for every `y ∈ Kⁿ`
(`Matrix.GeneralLinearGroup.map_mk_comp_eq_map_mk_comp_mulVec` then compares the classes of all
vectors). Then `h⁻¹ g ∈ GL_n(Ô)`, and if `T` and `T'` agree on the `N`-torsion, then
`h⁻¹ g ∈ K(N)`. Conversely, if `h⁻¹ g ∈ K(N)`, then `[y]_h = [y]_g` whenever `[y]_g` is killed by
`N`. The principal case `N = (a)` is spelled out for each statement.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_iff_forall_mul_mem`: `c ∈ NÔ` exactly when
  `c y` is integral whenever `N y` is.
* `IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_iff_forall_mulVec_sub_mem`: `g ∈ K(N)`
  exactly when `g ∈ GL_n(Ô)` and `g y - y` is integral whenever `N y` is;
  `IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_span_singleton_iff` for `N = (a)`.
* `Matrix.GeneralLinearGroup.inv_mul_mem_range_integralGL`: `h⁻¹ g ∈ GL_n(Ô)`.
* `Matrix.GeneralLinearGroup.inv_mul_mem_principalLevel`: `h⁻¹ g ∈ K(N)` when `T` and `T'` agree
  on the `N`-torsion; `Matrix.GeneralLinearGroup.inv_mul_mem_principalLevel_span_singleton` for
  `N = (a)`.
* `Matrix.GeneralLinearGroup.torsionClass_eq_of_inv_mul_mem_principalLevel`: if `h⁻¹ g ∈ K(N)`,
  then `[y]_h = [y]_g` for the classes `[y]_g` killed by `N`;
  `Matrix.GeneralLinearGroup.torsionClass_eq_of_inv_mul_mem_principalLevel_span_singleton` for
  `N = (a)`.

## Provenance

Adapted from `New.Variety.mem_levelGU_of_torsionClass_mulVec_eq`,
`New.Variety.torsionClass_mulVec_eq_of_mem_levelGU`,
`New.ThetaObject.TorusModel.mem_intGL_of_torsionPoint_eq` and the step `h_level` of
`New.ThetaObject.TorusModel.exists_mem_levelGU_of_comp_toFamily_eq` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which treat principal levels.
-/

public section

open Matrix
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- An element `c ∈ NÔ` times an adele `y` with `N y` integral is integral. -/
theorem mul_mem_integralAdeles_of_mem_completedIdeal {N : Ideal R} {c : integralAdeles R K}
    (hc : c ∈ completedIdeal K N) {y : 𝔸ᶠ[R, K]}
    (hy : ∀ b ∈ N, algebraMap R 𝔸ᶠ[R, K] b * y ∈ integralAdeles R K) :
    (c : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
  rw [completedIdeal_def, Ideal.map, Ideal.span] at hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    simpa using hy b hb
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [Subalgebra.coe_add, add_mul]
    exact add_mem hx hx'
  | smul o x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
    exact mul_mem o.prop hx

/-- **Completed ideals by multipliers.** For `N ≠ ⊥`, an element `c` of `Ô` lies in `NÔ` exactly
when `c y` is integral for every adele `y` with `N y` integral. -/
theorem mem_completedIdeal_iff_forall_mul_mem {N : Ideal R} (hN : N ≠ ⊥)
    {c : integralAdeles R K} :
    c ∈ completedIdeal K N ↔ ∀ y : 𝔸ᶠ[R, K],
      (∀ b ∈ N, algebraMap R 𝔸ᶠ[R, K] b * y ∈ integralAdeles R K) →
        (c : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K := by
  refine ⟨fun hc y hy ↦ mul_mem_integralAdeles_of_mem_completedIdeal hc hy, fun hc ↦ ?_⟩
  have hN' : (N : FractionalIdeal R⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 hN
  -- every `z ∈ N N⁻¹` has `z c ∈ NÔ`, and `1 ∈ N N⁻¹`
  suffices ∀ z ∈ (N : FractionalIdeal R⁰ K) * (N : FractionalIdeal R⁰ K)⁻¹,
      ∃ d ∈ completedIdeal K N, (d : 𝔸ᶠ[R, K]) = algebraMap K 𝔸ᶠ[R, K] z * c by
    obtain ⟨d, hd, hdc⟩ := this 1 (by
      rw [mul_inv_cancel₀ hN']
      exact FractionalIdeal.one_mem_one _)
    rw [map_one, one_mul] at hdc
    rwa [← Subtype.ext hdc]
  intro z hz
  refine FractionalIdeal.mul_induction_on
    (C := fun z ↦ ∃ d ∈ completedIdeal K N, (d : 𝔸ᶠ[R, K]) = algebraMap K 𝔸ᶠ[R, K] z * c) hz
    (fun b hb x hx ↦ ?_)
    fun z z' ⟨d, hd, e⟩ ⟨d', hd', e'⟩ ↦
      ⟨d + d', add_mem hd hd', by rw [Subalgebra.coe_add, e, e', map_add, add_mul]⟩
  obtain ⟨b, hbN, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hb
  rw [FractionalIdeal.inv_eq, FractionalIdeal.mem_div_iff_of_ne_zero hN'] at hx
  have hxy : (c : 𝔸ᶠ[R, K]) * algebraMap K 𝔸ᶠ[R, K] x ∈ integralAdeles R K := by
    refine hc _ fun b' hb' ↦ ?_
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1
      (hx _ (FractionalIdeal.mem_coeIdeal_of_mem (P := K) _ hb'))
    rw [IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K], ← map_mul, mul_comm, ← hr,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ r
  refine ⟨algebraMap R (integralAdeles R K) b * ⟨_, hxy⟩,
    Ideal.mul_mem_right _ _ (algebraMap_mem_completedIdeal hbN), ?_⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul,
    ← IsScalarTower.algebraMap_apply]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th entry of `g y - y` is `∑ⱼ (g - 1)ᵢⱼ yⱼ`. -/
private theorem mulVec_sub_apply (g : GL ι 𝔸ᶠ[R, K]) (y : ι → 𝔸ᶠ[R, K]) (i : ι) :
    ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i =
      ∑ j, ((g : Matrix ι ι 𝔸ᶠ[R, K]) - 1) i j * y j := by
  rw [← mulVec_apply_eq_sum, sub_mulVec, one_mulVec, Pi.sub_apply]

/-- **The principal level of `N` fixes the `N`-torsion.** If `g ∈ K(N)`, then `g y - y` is
integral for every `y` with `N y` integral. -/
theorem mulVec_sub_mem_of_mem_principalLevel {N : Ideal R} {g : GL ι 𝔸ᶠ[R, K]}
    (hg : g ∈ principalLevel K ι N) {y : ι → 𝔸ᶠ[R, K]}
    (hy : ∀ b ∈ N, ∀ j, algebraMap R 𝔸ᶠ[R, K] b * y j ∈ integralAdeles R K) (i : ι) :
    ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i ∈ integralAdeles R K := by
  obtain ⟨hg, -, hcong⟩ := mem_principalLevel_iff.1 hg
  rw [mulVec_sub_apply]
  refine Subalgebra.sum_mem _ fun j _ ↦ ?_
  have h := mul_mem_integralAdeles_of_mem_completedIdeal (hcong i j) fun b hb ↦ hy b hb j
  rcases eq_or_ne i j with rfl | hij <;> simpa [one_apply_eq, one_apply_ne, *] using h

/-- **The principal level of `N` is the stabilizer of the `N`-torsion.** For `N ≠ ⊥`, a matrix
`g ∈ GL_n(𝔸_f)` lies in `K(N)` exactly when it lies in `GL_n(Ô)` and `g y - y` is integral for
every `y` with `N y` integral. -/
theorem mem_principalLevel_iff_forall_mulVec_sub_mem {N : Ideal R} (hN : N ≠ ⊥)
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔ g ∈ (integralGL K ι).range ∧
      ∀ y : ι → 𝔸ᶠ[R, K], (∀ b ∈ N, ∀ j, algebraMap R 𝔸ᶠ[R, K] b * y j ∈ integralAdeles R K) →
        ∀ i, ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i ∈ integralAdeles R K := by
  refine ⟨fun hg ↦ ⟨?_, fun y hy ↦ mulVec_sub_mem_of_mem_principalLevel hg hy⟩, ?_⟩
  · obtain ⟨hg, hginv, -⟩ := mem_principalLevel_iff.1 hg
    exact mem_range_integralGL_iff.2 ⟨hg, hginv⟩
  rintro ⟨hgr, hfix⟩
  obtain ⟨hg, hginv⟩ := mem_range_integralGL_iff.1 hgr
  refine mem_principalLevel_iff.2 ⟨hg, hginv, fun i j ↦ ?_⟩
  refine (mem_completedIdeal_iff_forall_mul_mem hN).2 fun y hy ↦ ?_
  -- test on the vector `y e_j`
  have h := hfix (Pi.single j y) (fun b hb k ↦ by
    rcases eq_or_ne k j with rfl | hk
    · simpa using hy b hb
    · simp [hk]) i
  rw [mulVec_sub_apply] at h
  simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rcases eq_or_ne i j with rfl | hij <;> simpa [one_apply_eq, one_apply_ne, *] using h

/-- **The principal level of `a` fixes the `a`-torsion.** For `a ≠ 0` in `R`, a matrix
`g ∈ GL_n(𝔸_f)` lies in `K(a)` exactly when it lies in `GL_n(Ô)` and `g y - y` is integral for
every `y` with `a y` integral. -/
theorem mem_principalLevel_span_singleton_iff {a : R} (ha : a ≠ 0) {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι (Ideal.span {a}) ↔ g ∈ (integralGL K ι).range ∧
      ∀ y : ι → 𝔸ᶠ[R, K], (∀ j, algebraMap R 𝔸ᶠ[R, K] a * y j ∈ integralAdeles R K) →
        ∀ i, ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ y) i - y i ∈ integralAdeles R K := by
  rw [mem_principalLevel_iff_forall_mulVec_sub_mem (by simpa using ha)]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_left
    ⟨fun hy j ↦ hy a (Ideal.mem_span_singleton_self a) j, fun hy b hb j ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  rw [map_mul, mul_assoc]
  exact mul_mem (Subalgebra.algebraMap_mem _ r) (hy j)

end IsDedekindDomain.FiniteAdeleRing

section TorsionMaps

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {n : Type*} [Fintype n] [DecidableEq n] {G : Type*}

namespace Matrix.GeneralLinearGroup

variable {g h : GL n (FiniteAdeleRing R K)} {T T' : (n → AdeleQuotient R K) → G}

/-- Let `T`, `T'` be injective maps from `(𝔸_f / Ô)ⁿ` with `T 0 = T' 0` and `T [y]_g = T' [y]_h`
for every `y ∈ Kⁿ`. Then `h⁻¹ g` lies in `GL_n(Ô)`. -/
theorem inv_mul_mem_range_integralGL (hT : Function.Injective T) (hT' : Function.Injective T')
    (h0 : T 0 = T' 0) (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y)) :
    h⁻¹ * g ∈ (integralGL K n).range := by
  -- `h⁻¹ g` sends the integral vectors `e_j` to integral vectors
  have key {g h : GL n (FiniteAdeleRing R K)} {T T' : (n → AdeleQuotient R K) → G}
      (hT' : Function.Injective T') (h0 : T 0 = T' 0)
      (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y)) (i j : n) :
      (↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) i j ∈ integralAdeles R K := by
    have hu : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘
        (Pi.single j 1 : n → FiniteAdeleRing R K) = 0 :=
      mk_comp_eq_zero_iff.2 fun l ↦ by
        rcases eq_or_ne l j with rfl | hl
        · simp
        · simp [hl]
    have hmap := map_mk_comp_eq_map_mk_comp_mulVec hT' hgh (Pi.single j 1)
    rw [hu, h0] at hmap
    simpa using mk_comp_eq_zero_iff.1 (hT' hmap).symm i
  refine mem_range_integralGL_iff.2 ⟨key hT' h0 hgh, fun i j ↦ ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]
  exact key hT h0.symm (fun y ↦ (hgh y).symm) i j

/-- **Levels from torsion.** Let `T`, `T'` be injective maps from `(𝔸_f / Ô)ⁿ` with
`T [y]_g = T' [y]_h` for every `y ∈ Kⁿ`, and let `N ≠ ⊥` be an ideal of `R`. If `T` and `T'` agree
on the classes killed by `N`, then `h⁻¹ g` lies in the principal congruence level `K(N)`. -/
theorem inv_mul_mem_principalLevel (hT : Function.Injective T) (hT' : Function.Injective T')
    (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y)) {N : Ideal R}
    (hN : N ≠ ⊥) (hTN : ∀ s, (∀ b ∈ N, b • s = 0) → T s = T' s) :
    h⁻¹ * g ∈ principalLevel K n N := by
  refine (mem_principalLevel_iff_forall_mulVec_sub_mem hN).2
    ⟨inv_mul_mem_range_integralGL hT hT' (hTN 0 fun b _ ↦ smul_zero b) hgh, fun u hu i ↦ ?_⟩
  have h0 := (map_mk_comp_eq_map_mk_comp_mulVec hT' hgh u).symm.trans
    (hTN _ fun b hb ↦ smul_mk_comp_eq_zero_iff.2 (hu b hb))
  exact (Submodule.Quotient.eq _).1 (congrFun (hT' h0) i)

/-- **Levels from torsion, principal case.** Let `T`, `T'` be injective maps from `(𝔸_f / Ô)ⁿ`
with `T [y]_g = T' [y]_h` for every `y ∈ Kⁿ`, and let `a ≠ 0` in `R`. If `T` and `T'` agree on the
classes killed by `a`, then `h⁻¹ g` lies in `K(a)`. -/
theorem inv_mul_mem_principalLevel_span_singleton (hT : Function.Injective T)
    (hT' : Function.Injective T') (hgh : ∀ y : n → K, T (g.torsionClass y) = T' (h.torsionClass y))
    {a : R} (ha : a ≠ 0) (hTa : ∀ s, a • s = 0 → T s = T' s) :
    h⁻¹ * g ∈ principalLevel K n (Ideal.span {a}) :=
  inv_mul_mem_principalLevel hT hT' hgh (by simpa using ha) fun s hs ↦
    hTa s (hs a (Ideal.mem_span_singleton_self a))

/-- **Levels fix torsion classes.** If `h⁻¹ g` lies in the principal congruence level `K(N)`, then
`[y]_h = [y]_g` for every `y ∈ Kⁿ` whose class `[y]_g` is killed by `N`. -/
theorem torsionClass_eq_of_inv_mul_mem_principalLevel {N : Ideal R}
    (hk : h⁻¹ * g ∈ principalLevel K n N) {y : n → K}
    (hy : ∀ b ∈ N, b • g.torsionClass y = 0) : h.torsionClass y = g.torsionClass y := by
  set u : n → FiniteAdeleRing R K :=
    (↑g⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ fun j ↦ algebraMap K _ (y j)
  have hfix := mulVec_sub_mem_of_mem_principalLevel hk fun b hb ↦
    smul_mk_comp_eq_zero_iff.1 (by rw [← torsionClass_eq_mk_comp]; exact hy b hb)
  funext i
  -- `h⁻¹ v` is `(h⁻¹ g) (g⁻¹ v)`
  have hhu : (↑h⁻¹ : Matrix n n (FiniteAdeleRing R K)) *ᵥ (fun j ↦ algebraMap K _ (y j)) =
      (↑(h⁻¹ * g) : Matrix n n (FiniteAdeleRing R K)) *ᵥ u := by
    rw [Units.val_mul, ← mulVec_mulVec, mulVec_inv_mulVec]
  rw [torsionClass_apply, torsionClass_apply, hhu]
  exact (Submodule.Quotient.eq _).2 (hfix i)

/-- **Levels fix torsion classes, principal case.** If `h⁻¹ g` lies in `K(a)`, then
`[y]_h = [y]_g` for every `y ∈ Kⁿ` whose class `[y]_g` is killed by `a`. -/
theorem torsionClass_eq_of_inv_mul_mem_principalLevel_span_singleton {a : R}
    (hk : h⁻¹ * g ∈ principalLevel K n (Ideal.span {a})) {y : n → K}
    (hy : a • g.torsionClass y = 0) : h.torsionClass y = g.torsionClass y :=
  torsionClass_eq_of_inv_mul_mem_principalLevel hk fun b hb ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [mul_smul, hy, smul_zero]

end Matrix.GeneralLinearGroup

end TorsionMaps
