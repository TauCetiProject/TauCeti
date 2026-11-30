/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.EqualCharacteristic
public import TauCeti.RingTheory.Isocrystal.CyclicSlope
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Homogeneous
public import TauCeti.RingTheory.LaurentSeries.Level.Basis

import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Equal-characteristic Dieudonné–Manin classification

Over an algebraically closed field `k` of characteristic `p`, let `L = k((X))` carry the
arithmetic `p ^ f`-Frobenius `σ = coefficientFrobenius p f` (`f > 0`). This file proves that
every finite-dimensional `(L, σ)`-isocrystal `(V, Φ)` admits a coprime cyclic slope
decomposition (`TauCeti.dieudonneManinEqualChar`), and that the multiset of block slopes is
uniquely determined by `(V, Φ)`.

The proof finds a cyclic vector for `Φ ^ r - X ^ s` (`gcd(s, r) = 1`) by:
1. Choosing a minimal `L`-linear dependence `Φ ^ r v₀ + ∑ i < r, a_i Φ ^ i v₀ = 0` for a
   nonzero `v₀ ∈ V`.
2. Minimizing the Newton slope `ord(a_i) / (r - i) = s / m`, passing to the ramified level
   `Level k m` with parameter `u` (`u ^ m = X`), and rescaling to `Ψ = u ^ (-s) • Φ'`.
3. Solving the resulting integral homogeneous difference equation over `k⟦u⟧` via
   `TauCeti.LaurentSeries.exists_constantCoeff_ne_zero_powerSeries_eq_zero`, then descending to a
   `k((X))`-eigenvector and removing common factors of `(s, m)` via
   `TauCeti.LaurentSeries.exists_ne_zero_fixed_of_iterate_eq`.
4. Splitting off the cyclic sub-isocrystal using `TauCeti.FiniteIsocrystal.isSplitEpi_of_epi` and
   recursing on the quotient dimension.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), Theorem 4.5.7.
* J. Lurie, *Rationality of Frobenius slopes* (Dieudonné–Manin notes).
-/

public section

open scoped LaurentSeries PowerSeries TensorProduct
open CategoryTheory Finset Function HahnSeries

namespace TauCeti

section BaseChange

open TauCeti.LaurentSeries

/-- Lift the coefficient Frobenius on `k((X))` to the ramified extension `Level k m`. -/
noncomputable def levelFrobenius (p f : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (m : ℕ+) : Level k m ≃+* Level k m :=
  (Level.ringEquivLaurentSeries k m).trans
    ((LaurentSeries.coefficientFrobenius (k := k) p f).trans
      (Level.ringEquivLaurentSeries k m).symm)

variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p] {m : ℕ+}

@[simp]
theorem ringEquivLaurentSeries_levelFrobenius (x : Level k m) :
    Level.ringEquivLaurentSeries k m (levelFrobenius p f k m x) =
      LaurentSeries.coefficientFrobenius p f (Level.ringEquivLaurentSeries k m x) := by
  simp [levelFrobenius]

@[simp]
theorem levelFrobenius_symm_coe_powerSeries (z : k⟦X⟧) :
    levelFrobenius p f k m ((Level.ringEquivLaurentSeries k m).symm (z : k⸨X⸩)) =
      (Level.ringEquivLaurentSeries k m).symm
        ((PowerSeries.map (iterateFrobenius k p f) z : k⟦X⟧) : k⸨X⸩) := by
  apply (Level.ringEquivLaurentSeries k m).injective
  simp

@[simp]
theorem levelFrobenius_parameter :
    levelFrobenius p f k m (Level.parameter k m) = Level.parameter k m := by
  apply (Level.ringEquivLaurentSeries k m).injective
  simp

theorem levelFrobenius_algebraMap (x : k⸨X⸩) :
    levelFrobenius p f k m (algebraMap k⸨X⸩ (Level k m) x) =
      algebraMap k⸨X⸩ (Level k m) (LaurentSeries.coefficientFrobenius p f x) := by
  apply (Level.ringEquivLaurentSeries k m).injective
  simp only [ringEquivLaurentSeries_levelFrobenius, Level.algebraMap_apply,
    LaurentSeries.coe_coefficientFrobenius]
  exact _root_.LaurentSeries.mapRingHom_expand (iterateFrobenius k p f) m x

/-- The level Frobenius viewed as a `coefficientFrobenius`-semilinear `k((X))`-map. -/
noncomputable def levelFrobeniusSemilinear (p f : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] (m : ℕ+) :
    Level k m →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f : k⸨X⸩ →+* k⸨X⸩)]
      Level k m where
  toFun := levelFrobenius p f k m
  map_add' := map_add _
  map_smul' c x := by
    rw [Algebra.smul_def, map_mul, levelFrobenius_algebraMap, ← Algebra.smul_def]
    rfl

theorem levelFrobenius_basis (a : Fin m) :
    levelFrobenius p f k m (Level.basis k m a) = Level.basis k m a := by
  simp [Level.basis_apply]

/-- Base change of a `coefficientFrobenius p f`-semilinear map `Φ` on `V` to
`Level k m ⊗[k((X))] V`, acting as `levelFrobenius` on the left factor and `Φ` on the right. -/
noncomputable def baseChangeLevelFrobenius {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]
    (Φ : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f :
      k⸨X⸩ →+* k⸨X⸩)] V) :
    (Level k m ⊗[k⸨X⸩] V) →ₛₗ[(levelFrobenius p f k m : Level k m →+* Level k m)]
      (Level k m ⊗[k⸨X⸩] V) :=
  let F := TensorProduct.map (levelFrobeniusSemilinear p f k m) Φ
  { toFun := F
    map_add' := map_add F
    map_smul' := fun c x => by
      induction x using TensorProduct.inductionOn with
      | tmul l v =>
        have hL : c • (l ⊗ₜ[k⸨X⸩] v) = (c * l) ⊗ₜ[k⸨X⸩] v := rfl
        have hR : (↑(levelFrobenius p f k m) : Level k m →+* Level k m) c •
            (levelFrobenius p f k m l ⊗ₜ[k⸨X⸩] Φ v) =
            (levelFrobenius p f k m c * levelFrobenius p f k m l) ⊗ₜ[k⸨X⸩] Φ v := rfl
        rw [hL]
        simp only [F, TensorProduct.map_tmul, levelFrobeniusSemilinear, LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.coe_coe, map_mul]
        rw [← hR]
        rfl
      | add x y hx hy => simp [smul_add, map_add, hx, hy] }

@[simp]
theorem baseChangeLevelFrobenius_tmul {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]
    (Φ : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f :
      k⸨X⸩ →+* k⸨X⸩)] V)
    (l : Level k m) (v : V) :
    baseChangeLevelFrobenius Φ (l ⊗ₜ[k⸨X⸩] v) =
      levelFrobenius p f k m l ⊗ₜ[k⸨X⸩] Φ v := by
  simp [baseChangeLevelFrobenius, levelFrobeniusSemilinear]

/-- Project `Level k m ⊗[k((X))] V` onto the `a`-th coordinate of the power basis of
`Level k m`. -/
noncomputable def levelCoordProj {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V] (a : Fin m) :
    (Level k m ⊗[k⸨X⸩] V) →ₗ[k⸨X⸩] V :=
  (TensorProduct.lid k⸨X⸩ V).toLinearMap.comp (((Level.basis k m).coord a).rTensor V)

@[simp]
theorem levelCoordProj_tmul {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V] (a : Fin m)
    (l : Level k m) (v : V) :
    levelCoordProj a (l ⊗ₜ[k⸨X⸩] v) = (Level.basis k m).repr l a • v := by
  simp [levelCoordProj]

/-- Any nonzero element of `Level k m ⊗[k((X))] V` has a nonzero power-basis coordinate
projection. -/
theorem exists_levelCoordProj_ne_zero {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]
    {x : Level k m ⊗[k⸨X⸩] V} (hx : x ≠ 0) :
    ∃ a : Fin m, levelCoordProj (k := k) (m := m) a x ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply hx
  have hdecomp : ∀ z : Level k m ⊗[k⸨X⸩] V,
      z = ∑ a : Fin m, (Level.basis k m a) ⊗ₜ[k⸨X⸩] levelCoordProj a z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul l v =>
      simp only [levelCoordProj_tmul]
      conv_lhs => rw [← (Level.basis k m).sum_repr l]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [TensorProduct.smul_tmul]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hz₁, ← hz₂]
  have hz := hdecomp x
  simp only [hnone, TensorProduct.tmul_zero, Finset.sum_const_zero] at hz
  exact hz

/-- Power-basis coordinate projections intertwine `baseChangeLevelFrobenius Φ` and `Φ`. -/
theorem levelCoordProj_baseChangeLevelFrobenius {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]
    (Φ : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f :
      k⸨X⸩ →+* k⸨X⸩)] V)
    (a : Fin m) (x : Level k m ⊗[k⸨X⸩] V) :
    levelCoordProj a (baseChangeLevelFrobenius Φ x) = Φ (levelCoordProj a x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l v =>
    rw [baseChangeLevelFrobenius_tmul, levelCoordProj_tmul, levelCoordProj_tmul, map_smulₛₗ]
    congr 1
    have hsum : levelFrobenius p f k m l =
        ∑ b : Fin m, LaurentSeries.coefficientFrobenius p f ((Level.basis k m).repr l b) •
          Level.basis k m b := by
      conv_lhs => rw [← (Level.basis k m).sum_repr l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Algebra.smul_def, map_mul, levelFrobenius_algebraMap, levelFrobenius_basis,
        ← Algebra.smul_def]
    have hcoeff : ∀ (g : Fin m →₀ k⸨X⸩),
        g a = Finsupp.applyAddHom (M := k⸨X⸩) a g := fun _ => rfl
    rw [hsum, map_sum, hcoeff, _root_.map_sum]
    simp_rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finset.sum_eq_single a]
    · exact Finsupp.single_eq_same
    · intro b _ hb
      exact Finsupp.single_eq_of_ne hb.symm
    · intro ha'
      exact absurd (Finset.mem_univ a) ha'
  | add x y hx hy => simp [map_add, hx, hy]

/-- Power-basis coordinate projections intertwine iterates of `baseChangeLevelFrobenius Φ` and
iterates of `Φ`. -/
theorem levelCoordProj_baseChangeLevelFrobenius_iterate {V : Type*} [AddCommGroup V]
    [Module k⸨X⸩ V]
    (Φ : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f :
      k⸨X⸩ →+* k⸨X⸩)] V)
    (a : Fin m) (n : ℕ) (x : Level k m ⊗[k⸨X⸩] V) :
    levelCoordProj a ((baseChangeLevelFrobenius Φ)^[n] x) = Φ^[n] (levelCoordProj a x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, ih, levelCoordProj_baseChangeLevelFrobenius, ← iterate_succ_apply]

/-- `k((X))`-linear independence is preserved under base change to `Level k m`. -/
theorem linearIndependent_one_tmul_level {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]
    {ι : Type*} {u : ι → V} (hli : LinearIndependent k⸨X⸩ u) :
    LinearIndependent (Level k m) (fun i => (1 : Level k m) ⊗ₜ[k⸨X⸩] u i) := by
  let S := Submodule.span k⸨X⸩ (Set.range u)
  let bS : Module.Basis ι k⸨X⸩ S := Module.Basis.span hli
  obtain ⟨g, hg⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hret : ∀ i : ι, g (u i) = bS i := fun i => by
    have hb : S.subtype (bS i) = u i := congrArg Subtype.val (Module.Basis.span_apply hli i)
    rw [← hb]
    exact LinearMap.congr_fun hg (bS i)
  rw [linearIndependent_iff']
  intro s c hc i his
  have hc' : (∑ j ∈ s, c j ⊗ₜ[k⸨X⸩] u j) = 0 := by
    simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hc
  have hmap := congrArg (g.lTensor (Level k m)) hc'
  rw [map_zero, map_sum] at hmap
  have hmap' : (∑ j ∈ s, c j • (bS.baseChange (Level k m) j)) = 0 := by
    rw [← hmap]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hret j, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact linearIndependent_iff'.mp (bS.baseChange (Level k m)).linearIndependent s c hmap' i his

end BaseChange

section CyclicVector

open TauCeti.LaurentSeries

private theorem exists_minimal_linearDependent_iterate {L V : Type*} [Field L]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] {σ : L ≃+* L}
    (Φ : V →ₛₗ[(σ : L →+* L)] V) (hΦ : Function.Injective Φ) {v₀ : V}
    (hv₀ : v₀ ≠ 0) :
    ∃ (r : ℕ+) (a : Fin r → L), LinearIndependent L (fun j : Fin r => Φ^[j.val] v₀) ∧
      (∃ i : Fin r, a i ≠ 0) ∧ Φ^[r] v₀ + ∑ i : Fin r, a i • Φ^[i.val] v₀ = 0 := by
  classical
  set d := Module.finrank L V
  have hdep_succ : ¬ LinearIndependent L (fun j : Fin (d + 1) => Φ^[j.val] v₀) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp [d] at hcard
  have hex : ∃ n, ¬ LinearIndependent L (fun j : Fin n => Φ^[j.val] v₀) :=
    ⟨d + 1, hdep_succ⟩
  let r : ℕ := Nat.find hex
  have hr_dep : ¬ LinearIndependent L (fun j : Fin r => Φ^[j.val] v₀) := Nat.find_spec hex
  have hr_pos : 0 < r := by
    refine Nat.pos_of_ne_zero fun hr0 => ?_
    have hr_dep0 : ¬ LinearIndependent L (fun j : Fin 0 => Φ^[j.val] v₀) := hr0 ▸ hr_dep
    exact hr_dep0 linearIndependent_empty_type
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
  have hr_dep' : ¬ LinearIndependent L (fun j : Fin r'.succ => Φ^[j.val] v₀) := hr' ▸ hr_dep
  have hr'_pos : 0 < r' := by
    refine Nat.pos_of_ne_zero fun h0 => hr_dep' ?_
    rw [h0, linearIndependent_unique_iff]
    simpa using hv₀
  have hli : LinearIndependent L (fun j : Fin r' => Φ^[j.val] v₀) := by
    by_contra hbad
    have hle := Nat.find_min' hex hbad
    omega
  have hmem : Φ^[r'] v₀ ∈ Submodule.span L (Set.range fun j : Fin r' => Φ^[j.val] v₀) := by
    have hbad :
        ¬ LinearIndependent L (Fin.snoc (fun j : Fin r' => Φ^[j.val] v₀) (Φ^[r'] v₀)) := by
      have hfn : Fin.snoc (fun j : Fin r' => Φ^[j.val] v₀) (Φ^[r'] v₀) =
          (fun j : Fin (r' + 1) => Φ^[j.val] v₀) := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rwa [hfn]
    rw [linearIndependent_finSnoc, not_and, not_not] at hbad
    exact hbad hli
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hfin : Φ^[r'] v₀ + ∑ i : Fin r', (-c i) • Φ^[i.val] v₀ = 0 := by
    simp only [neg_smul, Finset.sum_neg_distrib]
    rw [hc, add_neg_eq_zero]
  let rp : ℕ+ := ⟨r', hr'_pos⟩
  refine ⟨rp, fun i => -c i, hli, ?_, hfin⟩
  by_contra hzero
  push Not at hzero
  have hcz : ∀ i, c i = 0 := fun i => neg_eq_zero.mp (hzero i)
  simp only [hcz, zero_smul, Finset.sum_const_zero] at hc
  exact hv₀ ((Function.Injective.iterate hΦ r') (by simpa using hc.symm))

private theorem exists_slope_normalized_relation {k : Type*} [Field k] (r : ℕ+)
    (a : Fin r → k⸨X⸩) (ha : ∃ i : Fin r, a i ≠ 0) :
    ∃ (i₀ : Fin r) (m : ℕ+) (s : ℤ) (d : Fin r → k⟦X⟧),
      (m : ℕ) = (r : ℕ) - i₀.val ∧
      PowerSeries.constantCoeff (d i₀) ≠ 0 ∧
      ∀ i : Fin r, (d i : k⸨X⸩) =
        LaurentSeries.expand k m (a i) * single (-(((r : ℕ) - i.val : ℕ) : ℤ) * s) 1 := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun i => a i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ :=
    Finset.exists_min_image S (fun i => ((a i).order : ℚ) / ((r : ℕ) - i.val : ℕ)) hS
  have hi₀_ne : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  let m : ℕ+ := ⟨(r : ℕ) - i₀.val, Nat.sub_pos_of_lt i₀.isLt⟩
  set s : ℤ := (a i₀).order
  have hslope : ∀ i : Fin r, a i ≠ 0 →
      (((r : ℕ) - i.val : ℕ) : ℤ) * s ≤ (m : ℤ) * (a i).order := by
    intro i hi
    have h := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast m.pos)
      (by exact_mod_cast Nat.sub_pos_of_lt i.isLt)] at h
    have h' : s * (((r : ℕ) - i.val : ℕ) : ℤ) ≤ (a i).order * (m : ℤ) := by
      exact_mod_cast h
    linarith
  have hmem : ∀ i : Fin r,
      LaurentSeries.expand k m (a i) * single (-(((r : ℕ) - i.val : ℕ) : ℤ) * s) 1 ∈
        Set.range (ofPowerSeries ℤ k) := by
    intro i
    rw [LaurentSeries.mem_range_ofPowerSeries_iff]
    intro n hn
    rw [coeff_mul_single, mul_one]
    by_cases hi : a i = 0
    · rw [hi, map_zero, HahnSeries.coeff_zero]
    refine LaurentSeries.coeff_expand_of_lt_mul_order m ?_
    linarith [hslope i hi]
  choose d hd using hmem
  refine ⟨i₀, m, s, d, rfl, ?_, hd⟩
  have h0 := ofPowerSeries_apply_coeff (Γ := ℤ) (d i₀) 0
  have hexp0 : (0 : ℤ) - -(((r : ℕ) - i₀.val : ℕ) : ℤ) * s =
      (((r : ℕ) - i₀.val : ℕ) : ℤ) * s := by ring
  rw [Nat.cast_zero, hd i₀, coeff_mul_single, mul_one, hexp0] at h0
  have hcoeff : (LaurentSeries.expand k m (a i₀)).coeff (((r : ℕ) - i₀.val : ℕ) * s) =
      (a i₀).coeff s := by
    simpa [m] using LaurentSeries.coeff_expand_mul m (a i₀) s
  rw [hcoeff, PowerSeries.coeff_zero_eq_constantCoeff] at h0
  rw [← h0]
  exact coeff_order_eq_zero.not.mpr hi₀_ne

private theorem exists_fixed_vector_of_powerSeries_relation {p : ℕ} [Fact p.Prime] (f : ℕ+)
    {k : Type*} [Field k] [CharP k p] [IsAlgClosed k] (m : ℕ+)
    {V' : Type*} [AddCommGroup V'] [Module (Level k m) V']
    (Ψ : V' →ₛₗ[(levelFrobenius p f k m : Level k m →+* Level k m)] V')
    {r : ℕ+} {v' : V'} (hli : LinearIndependent (Level k m) (fun j : Fin r => Ψ^[j.val] v'))
    {b : Fin r → Level k m} {d : Fin r → k⟦X⟧}
    (hb : ∀ i : Fin r, Level.ringEquivLaurentSeries k m (b i) = (d i : k⸨X⸩))
    (hd0 : ∃ i₀ : Fin r, PowerSeries.constantCoeff (d i₀) ≠ 0)
    (hrel : Ψ^[r] v' + ∑ i : Fin r, b i • Ψ^[i.val] v' = 0) :
    ∃ u' : V', u' ≠ 0 ∧ Ψ u' = u' := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.ne_zero
  let σ' := levelFrobenius p f k m
  have hpow_σ' : ∀ (t : ℕ) (x : Level k m),
      Level.ringEquivLaurentSeries k m (σ'^[t] x) =
        (LaurentSeries.coefficientFrobenius p f)^[t] (Level.ringEquivLaurentSeries k m x) := by
    intro t x
    induction t generalizing x with
    | zero => rfl
    | succ t ih => simp [iterate_succ_apply, ih, σ']
  let c : Fin r → k⟦X⟧ := fun j =>
    PowerSeries.map (iterateFrobenius k p (f * j.val)) (d ⟨(r : ℕ) - 1 - j.val, by omega⟩)
  have hc0 : ∃ j : Fin r, PowerSeries.constantCoeff (c j) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hd0
    refine ⟨⟨(r : ℕ) - 1 - i₀.val, by omega⟩, ?_⟩
    have hidx : (⟨(r : ℕ) - 1 - ((r : ℕ) - 1 - i₀.val), by omega⟩ : Fin r) = i₀ :=
      Fin.ext (by dsimp only; omega)
    dsimp only [c]
    rw [hidx, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    have hne : iterateFrobenius k p (f * ((r : ℕ) - 1 - i₀.val))
        (PowerSeries.constantCoeff (d i₀)) ≠ 0 := by
      rw [iterateFrobenius_def]
      exact pow_ne_zero _ hi₀
    exact hne
  obtain ⟨z₀, hz₀_ne, hz₀_eq⟩ :=
    LaurentSeries.exists_constantCoeff_ne_zero_powerSeries_eq_zero f.pos c hc0
  let z : Level k m := (Level.ringEquivLaurentSeries k m).symm (z₀ : k⸨X⸩)
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hz₀_ne
    have hz0 : (z₀ : k⸨X⸩) = 0 := by
      simpa [z] using congrArg (Level.ringEquivLaurentSeries k m) h0
    have : z₀ = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (hz0.trans (map_zero _).symm)
    simp [this]
  have hz_eq : z + ∑ j : Fin r, σ'^[j.val] (b ⟨(r : ℕ) - 1 - j.val, by omega⟩) *
      σ'^[j.val + 1] z = 0 := by
    apply (Level.ringEquivLaurentSeries k m).injective
    rw [map_add, map_zero, map_sum]
    have hz_val : Level.ringEquivLaurentSeries k m z = (z₀ : k⸨X⸩) := by simp [z]
    have hz0' : (∑ j : Fin r, Level.ringEquivLaurentSeries k m
        (σ'^[j.val] (b ⟨(r : ℕ) - 1 - j.val, by omega⟩) * σ'^[j.val + 1] z)) =
        ((∑ j : Fin r, c j *
          PowerSeries.map (iterateFrobenius k p (f * (j.val + 1))) z₀ : k⟦X⟧) :
            k⸨X⸩) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hpow_σ', hpow_σ', hb, hz_val,
        LaurentSeries.coefficientFrobenius_iterate, LaurentSeries.coefficientFrobenius_iterate,
        LaurentSeries.coefficientFrobenius_coe, LaurentSeries.coefficientFrobenius_coe, map_mul]
    rw [hz0', hz_val, ← map_add, hz₀_eq, map_zero]
  let y : Fin r → Level k m := fun i =>
    - ∑ j ∈ Finset.range (i.val + 1), σ'^[j] (b ⟨i.val - j, by omega⟩) * σ'^[j + 1] z
  let e : Fin (n + 1) ≃ Fin r := finCongr hn.symm
  have he_last : e (Fin.last n) = ⟨(r : ℕ) - 1, by omega⟩ := Fin.ext (by simp [e]; omega)
  have hy_last : y ⟨(r : ℕ) - 1, by omega⟩ = z := by
    have hsum : y ⟨(r : ℕ) - 1, by omega⟩ =
        - ∑ j : Fin r,
          σ'^[j.val] (b ⟨(r : ℕ) - 1 - j.val, by omega⟩) * σ'^[j.val + 1] z := by
      simp only [y, neg_inj]
      have hlen : (⟨(r : ℕ) - 1, by omega⟩ : Fin r).val + 1 = n + 1 := by dsimp; omega
      rw [hlen]
      symm
      refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr (by omega))
        (fun _ _ _ _ h => Fin.ext h) (fun x hx => ⟨⟨x, by rw [Finset.mem_range] at hx; omega⟩,
          Finset.mem_univ _, rfl⟩) (fun j _ => rfl)
    rw [hsum, neg_eq_iff_add_eq_zero, add_comm]
    exact hz_eq
  have hy_zero : y ⟨0, r.pos⟩ = - (b ⟨0, r.pos⟩ * σ' z) := by
    simp [y]
  have hy_succ : ∀ j : Fin n, y ⟨j.val + 1, by omega⟩ =
      σ' (y ⟨j.val, by omega⟩) - b ⟨j.val + 1, by omega⟩ * σ' z := by
    intro j
    simp only [y]
    have hsub0 : (⟨j.val + 1 - 0, by omega⟩ : Fin r) = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
    rw [Finset.sum_range_succ', iterate_zero_apply, iterate_one, hsub0, neg_add', map_neg,
      map_sum]
    congr 1
    rw [neg_inj]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub : (⟨j.val + 1 - (t + 1), by omega⟩ : Fin r) = ⟨j.val - t, by omega⟩ :=
      Fin.ext (Nat.succ_sub_succ j.val t)
    rw [map_mul, ← iterate_succ_apply' σ', ← iterate_succ_apply' σ', hsub]
  let u' : V' := ∑ i : Fin r, y i • Ψ^[i.val] v'
  refine ⟨u', fun hu' => ?_, ?_⟩
  · have hz' := (linearIndependent_iff'.mp hli Finset.univ y (by simpa [u'] using hu'))
      ⟨(r : ℕ) - 1, by omega⟩ (Finset.mem_univ _)
    exact hz_ne (hy_last ▸ hz')
  · have he0 : e 0 = ⟨0, r.pos⟩ := Fin.ext rfl
    have he_succ : ∀ j : Fin n, e j.succ = ⟨j.val + 1, by omega⟩ := fun _ => Fin.ext rfl
    rw [map_sum]
    simp_rw [map_smulₛₗ, RingHom.coe_coe, ← iterate_succ_apply' Ψ]
    have hlhs : (∑ i : Fin r, σ' (y i) • Ψ^[i.val + 1] v') =
        (∑ j : Fin n, σ' (y ⟨j.val, by omega⟩) • Ψ^[j.val + 1] v') +
          σ' (y ⟨(r : ℕ) - 1, by omega⟩) • Ψ^[r] v' := by
      rw [← Equiv.sum_comp e (fun i : Fin r => σ' (y i) • Ψ^[i.val + 1] v'),
        Fin.sum_univ_castSucc]
      congr 1
      rw [he_last]
      simp [hn]
    have hrel' : Ψ^[r] v' = - ∑ i : Fin r, b i • Ψ^[i.val] v' :=
      eq_neg_of_add_eq_zero_left hrel
    have hterm : σ' (y ⟨(r : ℕ) - 1, by omega⟩) • Ψ^[r] v' =
        - ∑ i : Fin r, (b i * σ' z) • Ψ^[i.val] v' := by
      rw [hy_last, hrel', smul_neg, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]
    have hsplit : (∑ i : Fin r, (b i * σ' z) • Ψ^[i.val] v') =
        (b ⟨0, r.pos⟩ * σ' z) • Ψ^[0] v' +
          ∑ j : Fin n, (b ⟨j.val + 1, by omega⟩ * σ' z) • Ψ^[j.val + 1] v' := by
      rw [← Equiv.sum_comp e (fun i : Fin r => (b i * σ' z) • Ψ^[i.val] v'),
        Fin.sum_univ_succ]
      simp_rw [he0, he_succ]
    have hu_split : (∑ i : Fin r, y i • Ψ^[i.val] v') =
        y ⟨0, r.pos⟩ • Ψ^[0] v' +
          ∑ j : Fin n, y ⟨j.val + 1, by omega⟩ • Ψ^[j.val + 1] v' := by
      rw [← Equiv.sum_comp e (fun i : Fin r => y i • Ψ^[i.val] v'), Fin.sum_univ_succ]
      simp_rw [he0, he_succ]
    have hdiff : (∑ j : Fin n, σ' (y ⟨j.val, by omega⟩) • Ψ^[j.val + 1] v') +
        (- ∑ j : Fin n, (b ⟨j.val + 1, by omega⟩ * σ' z) • Ψ^[j.val + 1] v') =
        ∑ j : Fin n, y ⟨j.val + 1, by omega⟩ • Ψ^[j.val + 1] v' := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, ← hy_succ]
    calc (∑ i : Fin r, σ' (y i) • Ψ^[i.val + 1] v')
        = ((∑ j : Fin n, σ' (y ⟨j.val, by omega⟩) • Ψ^[j.val + 1] v') +
            (- ∑ j : Fin n, (b ⟨j.val + 1, by omega⟩ * σ' z) • Ψ^[j.val + 1] v')) +
            (-((b ⟨0, r.pos⟩ * σ' z) • Ψ^[0] v')) := by
          rw [hlhs, hterm, hsplit, neg_add, add_comm (-((b ⟨0, r.pos⟩ * σ' z) • Ψ^[0] v')),
            ← add_assoc]
      _ = u' := by
          rw [hdiff, ← neg_smul, ← hy_zero, add_comm, ← hu_split]

private theorem exists_ne_zero_iterate_eq_single_zpow {p : ℕ} [Fact p.Prime] (f : ℕ+)
    {k V : Type*} [Field k] [CharP k p] [IsAlgClosed k] [AddCommGroup V] [Module k⸨X⸩ V]
    [FiniteDimensional k⸨X⸩ V] [Nontrivial V]
    (Φ : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f :
      k⸨X⸩ →+* k⸨X⸩)] V)
    (hΦ : Function.Bijective Φ) :
    ∃ (s : ℤ) (r : ℕ+) (u : V), s.natAbs.Coprime r ∧ u ≠ 0 ∧
      Φ^[r] u = (single 1 1 : k⸨X⸩) ^ s • u := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨r, a, hli, ha, hrel⟩ := exists_minimal_linearDependent_iterate Φ hΦ.injective hv₀
  obtain ⟨i₀, m, s, d, _, hd0, hd⟩ := exists_slope_normalized_relation r a ha
  let u : Level k m := Level.parameter k m
  have hu_ne : u ≠ 0 := by
    intro h0
    apply single_ne_zero (one_ne_zero (α := k)) (a := (1 : ℤ))
    simpa [u] using congrArg (Level.ringEquivLaurentSeries k m) h0
  let σ' : Level k m ≃+* Level k m := levelFrobenius p f k m
  let Φ' : (Level k m ⊗[k⸨X⸩] V) →ₛₗ[(σ' : Level k m →+* Level k m)]
      (Level k m ⊗[k⸨X⸩] V) := baseChangeLevelFrobenius Φ
  have hσ'_u : ∀ z : ℤ, σ' (u ^ z) = u ^ z := fun z => by
    rw [map_zpow₀]
    congr 1
    exact levelFrobenius_parameter
  let Ψ : (Level k m ⊗[k⸨X⸩] V) →ₛₗ[(σ' : Level k m →+* Level k m)]
      (Level k m ⊗[k⸨X⸩] V) := (u ^ (-s)) • Φ'
  have hΨ_iter : ∀ (t : ℕ) (x : Level k m ⊗[k⸨X⸩] V),
      Ψ^[t] x = u ^ (-((t : ℤ) * s)) • Φ'^[t] x := by
    intro t x
    induction t generalizing x with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply', ih]
      have hsm : Ψ (u ^ (-((t : ℤ) * s)) • Φ'^[t] x) =
          u ^ (-s) • Φ' (u ^ (-((t : ℤ) * s)) • Φ'^[t] x) := rfl
      rw [hsm, map_smulₛₗ, RingHom.coe_coe, hσ'_u, smul_smul, ← zpow_add₀ hu_ne,
        ← iterate_succ_apply' Φ']
      congr 2
      push_cast
      ring
  have hΦ'_iter : ∀ (t : ℕ) (x : Level k m ⊗[k⸨X⸩] V),
      Φ'^[t] x = u ^ ((t : ℤ) * s) • Ψ^[t] x := fun t x => by
    rw [hΨ_iter, smul_smul, ← zpow_add₀ hu_ne, add_neg_cancel, zpow_zero, one_smul]
  have hΦ'_tmul : ∀ (t : ℕ) (v : V), Φ'^[t] ((1 : Level k m) ⊗ₜ[k⸨X⸩] v) =
      (1 : Level k m) ⊗ₜ[k⸨X⸩] Φ^[t] v := by
    intro t v
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [iterate_succ_apply' Φ', ih, baseChangeLevelFrobenius_tmul, map_one,
        iterate_succ_apply' Φ]
  let v' : Level k m ⊗[k⸨X⸩] V := (1 : Level k m) ⊗ₜ[k⸨X⸩] v₀
  have hli_v' : LinearIndependent (Level k m) (fun j : Fin r => Ψ^[j.val] v') := by
    have h1 := linearIndependent_one_tmul_level (m := m) hli
    have h2 : (fun j : Fin r => Ψ^[j.val] v') =
        fun j : Fin r => Units.mk0 (u ^ (-((j.val : ℤ) * s))) (zpow_ne_zero _ hu_ne) •
          ((1 : Level k m) ⊗ₜ[k⸨X⸩] Φ^[j.val] v₀) := by
      ext j
      rw [hΨ_iter, hΦ'_tmul]
      rfl
    rw [h2]
    exact h1.units_smul _
  let b : Fin r → Level k m := fun i =>
    algebraMap k⸨X⸩ (Level k m) (a i) * u ^ (-(((r : ℕ) - i.val : ℕ) : ℤ) * s)
  have hb : ∀ i : Fin r, Level.ringEquivLaurentSeries k m (b i) = (d i : k⸨X⸩) := fun i => by
    have hsingle : (single 1 (1 : k)) ^ (-(((r : ℕ) - i.val : ℕ) : ℤ) * s) =
        single (-(((r : ℕ) - i.val : ℕ) : ℤ) * s) 1 := by
      rw [← val_unitX (R := k), ← Units.val_zpow_eq_zpow_val, val_unitX_zpow]
    rw [hd i, map_mul, Level.algebraMap_apply, map_zpow₀, Level.ringEquiv_parameter, hsingle]
  have hrel_v' : Ψ^[r] v' + ∑ i : Fin r, b i • Ψ^[i.val] v' = 0 := by
    have ht0 := congrArg (TensorProduct.mk k⸨X⸩ (Level k m) V 1) hrel
    rw [map_zero, map_add, map_sum] at ht0
    have ht1 : Φ'^[r] v' +
        ∑ i : Fin r, algebraMap k⸨X⸩ (Level k m) (a i) • Φ'^[i.val] v' = 0 := by
      simpa [v', hΦ'_tmul, TensorProduct.tmul_smul, algebraMap_smul] using ht0
    have ht2 := congrArg (u ^ (-((r : ℕ) : ℤ) * s) • ·) ht1
    have hneg_r : -((r : ℕ) : ℤ) * s = -(((r : ℕ) : ℤ) * s) := by ring
    rw [smul_zero, smul_add, Finset.smul_sum, hneg_r, ← hΨ_iter r v'] at ht2
    rw [← ht2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ'_iter i.val v', smul_smul, smul_smul]
    congr 1
    have hexp :
        -(((r : ℕ) - i.val : ℕ) : ℤ) * s = -(((r : ℕ) : ℤ) * s) + (i.val : ℤ) * s := by
      rw [Nat.cast_sub i.isLt.le]
      ring
    simp only [b, hexp, zpow_add₀ hu_ne]
    ring
  obtain ⟨u', hu'_ne, hu'_fix⟩ :=
    exists_fixed_vector_of_powerSeries_relation f m Ψ hli_v' hb ⟨i₀, hd0⟩ hrel_v'
  have hΦ'_u' : Φ' u' = u ^ s • u' := by
    have h1 := congrArg (u ^ s • ·) hu'_fix
    dsimp only [Ψ, LinearMap.smul_apply] at h1
    rwa [smul_smul, ← zpow_add₀ hu_ne, add_neg_cancel, zpow_zero, one_smul] at h1
  have hΦ'_pow : ∀ t : ℕ, Φ'^[t] u' = u ^ ((t : ℤ) * s) • u' := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply' Φ', ih, map_smulₛₗ, RingHom.coe_coe, hσ'_u, hΦ'_u', smul_smul,
        ← zpow_add₀ hu_ne]
      congr 2
      push_cast
      ring
  obtain ⟨a₀, ha₀⟩ := exists_levelCoordProj_ne_zero (k := k) (m := m) hu'_ne
  let w : V := levelCoordProj a₀ u'
  have hw_m : Φ^[m] w = (single 1 1 : k⸨X⸩) ^ s • w := by
    have hproj := congrArg (levelCoordProj (V := V) a₀) (hΦ'_pow m)
    rw [levelCoordProj_baseChangeLevelFrobenius_iterate] at hproj
    have hpow_m : u ^ (((m : ℕ) : ℤ) * s) =
        algebraMap k⸨X⸩ (Level k m) ((single 1 1 : k⸨X⸩) ^ s) := by
      rw [zpow_mul, zpow_natCast, Level.parameter_pow, map_zpow₀]
    rw [hpow_m, algebraMap_smul, map_smul] at hproj
    exact hproj
  -- Divide `(s, m)` by `gcd(|s|, m)` and descend from `Φ^[m]` to `Φ^[m / gcd]`.
  let g : ℕ := Nat.gcd s.natAbs (m : ℕ)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ m.pos
  let r' : ℕ := (m : ℕ) / g
  have hr'_pos : 0 < r' := Nat.div_pos (Nat.gcd_le_right _ m.pos) hg_pos
  have hr'_mul : r' * g = (m : ℕ) := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  let s' : ℤ := s / (g : ℤ)
  have hs'_mul : s' * (g : ℤ) = s :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hcop' : s'.natAbs.Coprime r' := by
    have h1 : s.natAbs = s'.natAbs * g := by
      have := congrArg Int.natAbs hs'_mul
      simpa [Int.natAbs_mul] using this.symm
    have h2 : g = Nat.gcd s'.natAbs r' * g := by
      calc g = Nat.gcd s.natAbs (m : ℕ) := rfl
        _ = Nat.gcd (s'.natAbs * g) (r' * g) := by rw [h1, hr'_mul]
        _ = Nat.gcd s'.natAbs r' * g := Nat.gcd_mul_right _ _ _
    have hgcd1 : Nat.gcd s'.natAbs r' = 1 :=
      Nat.eq_of_mul_eq_mul_right hg_pos (by simpa using h2.symm)
    exact hgcd1
  have hΦpow_smul : ∀ (c : k⸨X⸩) (x : V), Φ^[r'] (c • x) =
      LaurentSeries.coefficientFrobenius (k := k) p (f * r') c • Φ^[r'] x := by
    intro c x
    have h : ∀ t : ℕ, Φ^[t] (c • x) =
        (LaurentSeries.coefficientFrobenius (k := k) p f)^[t] c • Φ^[t] x := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => simp only [iterate_succ_apply', ih, map_smulₛₗ, RingHom.coe_coe]
    rw [← LaurentSeries.coefficientFrobenius_iterate]
    exact h r'
  let Φpow : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p (f * r') :
      k⸨X⸩ →+* k⸨X⸩)] V :=
    { toFun := Φ^[r']
      map_add' := fun x y => by
        induction r' with
        | zero => rfl
        | succ t ih => simp only [iterate_succ_apply', ih, map_add]
      map_smul' := hΦpow_smul }
  have hΦpow_apply : ∀ y : V, Φpow y = Φ^[r'] y := fun _ => rfl
  have hX_ne : (single 1 (1 : k) : k⸨X⸩) ≠ 0 := single_ne_zero one_ne_zero
  have hσ_X : ∀ (n : ℕ) (z : ℤ),
      LaurentSeries.coefficientFrobenius (k := k) p n (single 1 (1 : k) ^ z) =
        single 1 (1 : k) ^ z := fun n z => by
    rw [map_zpow₀, LaurentSeries.coefficientFrobenius_single, one_pow]
  let Ψ' : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p (f * r') :
      k⸨X⸩ →+* k⸨X⸩)] V :=
    ((single 1 1 : k⸨X⸩) ^ (-s')) • Φpow
  have hΨ'_iter : ∀ (t : ℕ) (x : V),
      Ψ'^[t] x = (single 1 1 : k⸨X⸩) ^ (-((t : ℤ) * s')) • Φ^[r' * t] x := fun t x => by
    induction t generalizing x with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply', ih]
      dsimp only [Ψ', LinearMap.smul_apply]
      rw [hΦpow_apply, hΦpow_smul, hσ_X, smul_smul, ← zpow_add₀ hX_ne, ← iterate_add_apply,
        add_comm r' (r' * t), ← Nat.mul_succ]
      congr 2
      push_cast
      ring
  have hw_fix : Ψ'^[g] w = w := by
    rw [hΨ'_iter, hr'_mul, hw_m, smul_smul, mul_comm (g : ℤ) s', hs'_mul, ← zpow_add₀ hX_ne,
      neg_add_cancel, zpow_zero, one_smul]
  obtain ⟨u₀, hu₀_ne, hu₀_fix⟩ :=
    LaurentSeries.exists_ne_zero_fixed_of_iterate_eq (Nat.mul_pos f.pos hr'_pos) hg_pos Ψ' ha₀
      hw_fix
  refine ⟨s', ⟨r', hr'_pos⟩, u₀, hcop', hu₀_ne, ?_⟩
  have h1 := congrArg ((single 1 1 : k⸨X⸩) ^ s' • ·) hu₀_fix
  dsimp only [Ψ', LinearMap.smul_apply] at h1
  rw [hΦpow_apply] at h1
  rwa [smul_smul, ← zpow_add₀ hX_ne, add_neg_cancel, zpow_zero, one_smul] at h1

private theorem val_finRotate_eq (r : ℕ) (hr : 0 < r) (j : Fin r) :
    (finRotate r j).val = if j.val + 1 = r then 0 else j.val + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [coe_finRotate]
  split_ifs with h1 h2
  · rfl
  · simp_all
  · exfalso
    apply h1
    ext
    dsimp
    omega
  · rfl

private theorem exists_cyclicSlopeDecomposition (p : ℕ) [Fact p.Prime] (f : ℕ+)
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k] (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module k⸨X⸩ V] [FiniteDimensional k⸨X⸩ V],
      Module.finrank k⸨X⸩ V = n →
      ∀ (Φ : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f :
          k⸨X⸩ →+* k⸨X⸩)] V),
        Function.Bijective Φ →
        Nonempty (CyclicSlopeDecomposition Φ (single 1 1 : k⸨X⸩)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ hn Φ hΦ
    rcases eq_or_ne n 0 with rfl | hn0
    · have : Subsingleton V := Module.finrank_zero_iff.mp hn
      exact ⟨CyclicSlopeDecomposition.empty⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (hn ▸ Nat.pos_of_ne_zero hn0)
    obtain ⟨s, r, u, hcop, hu, hiter⟩ := exists_ne_zero_iterate_eq_single_zpow f Φ hΦ
    let σ : k⸨X⸩ ≃+* k⸨X⸩ := LaurentSeries.coefficientFrobenius p f
    have hX_ne : (single 1 (1 : k) : k⸨X⸩) ≠ 0 := single_ne_zero one_ne_zero
    have hσX : σ (single 1 1 : k⸨X⸩) = (single 1 1 : k⸨X⸩) := by
      simp [σ, LaurentSeries.coefficientFrobenius_single]
    have hv : ∀ x : k⸨X⸩, Valued.v (σ x) = Valued.v x := fun x => by
      simp [σ, LaurentSeries.coe_coefficientFrobenius]
    have hvX : Valued.v (single 1 (1 : k) : k⸨X⸩) = WithZero.exp (-1) := by
      rw [LaurentSeries.valuation_eq_exp_neg_order hX_ne, order_single one_ne_zero]
    let ι : (Fin r → k⸨X⸩) →ₗ[k⸨X⸩] V := standardBlockHomOfIterate Φ u
    have hι_inj : Injective ι :=
      standardBlockHomOfIterate_injective r.pos hcop hX_ne hσX hv (Or.inl hvX) hu hiter
    let W : Submodule k⸨X⸩ V := LinearMap.range ι
    have hW : ∀ w ∈ W, Φ w ∈ W := by
      rintro _ ⟨x, rfl⟩
      exact ⟨standardBlockFrobenius σ (single 1 1) s r x,
        standardBlockHomOfIterate_intertwines r.pos Φ hiter x⟩
    let σAlg : k⸨X⸩ ≃ₐ[ℤ] k⸨X⸩ := AlgEquiv.ofRingEquiv (f := σ) fun c => by simp
    let D : FiniteIsocrystal σAlg := FiniteIsocrystal.of σAlg V Φ hΦ
    have : Epi (D.quotientπ W hW) := inferInstance
    have hsplit : IsSplitEpi (D.quotientπ W hW) :=
      FiniteIsocrystal.isSplitEpi_of_epi rfl f.pos (D.quotientπ W hW)
    let sec : D.quotient W hW ⟶ D := section_ (D.quotientπ W hW)
    have hsec : ∀ q : V ⧸ W, W.mkQ (sec.hom q) = q := fun q => by
      have hcomp := LinearMap.congr_fun
        (congrArg FiniteIsocrystal.Hom.hom (IsSplitEpi.id (D.quotientπ W hW))) q
      rw [FiniteIsocrystal.hom_comp, FiniteIsocrystal.hom_id, D.quotientπ_hom W hW] at hcomp
      exact hcomp
    let ΦW : W →ₛₗ[(σ : k⸨X⸩ →+* k⸨X⸩)] W := Φ.restrict hW
    let ΦQ : (V ⧸ W) →ₛₗ[(σ : k⸨X⸩ →+* k⸨X⸩)] (V ⧸ W) :=
      D.quotientFrobenius W hW
    have hΦQ : Function.Bijective ΦQ := (D.quotient W hW).frobenius_bijective
    let eW : (Fin r → k⸨X⸩) ≃ₗ[k⸨X⸩] W :=
      LinearEquiv.ofBijective ι.rangeRestrict ⟨fun x y h => hι_inj (congrArg Subtype.val h),
        ι.surjective_rangeRestrict⟩
    have heW_val : ∀ x, (eW x).val = ι x := fun _ => rfl
    let bW : Module.Basis (Fin r) k⸨X⸩ W := (Pi.basisFun k⸨X⸩ (Fin r)).map eW
    have hbW_val : ∀ j : Fin r, (bW j).val = Φ^[j.val] u := fun j => by
      rw [Module.Basis.map_apply, Pi.basisFun_apply, heW_val]
      exact standardBlockHomOfIterate_single Φ u j
    have hDW_iter : ∀ j : Fin r,
        ΦW (bW j) = (if j.val + 1 = r then (single 1 1 : k⸨X⸩) ^ s else 1) •
          bW (finRotate r j) := by
      intro j
      apply Subtype.ext
      dsimp only [ΦW, LinearMap.restrict_apply]
      rw [hbW_val, Submodule.coe_smul, hbW_val, ← iterate_succ_apply' Φ,
        val_finRotate_eq r r.pos j]
      split_ifs with hj
      · rw [Nat.succ_eq_add_one, hj, iterate_zero_apply, hiter]
      · rw [Nat.succ_eq_add_one, one_smul]
    let DW : CyclicSlopeDecomposition ΦW (single 1 1 : k⸨X⸩) :=
      CyclicSlopeDecomposition.single hcop bW hDW_iter
    have hW_fin : Module.finrank k⸨X⸩ W = r := by
      rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
    have hq_lt : Module.finrank k⸨X⸩ (V ⧸ W) < n := by
      have hsum := W.finrank_quotient_add_finrank
      have := r.pos
      omega
    obtain ⟨DQ⟩ := ih _ hq_lt (V ⧸ W) rfl ΦQ hΦQ
    let e : (W × (V ⧸ W)) ≃ₗ[k⸨X⸩] V :=
      { toFun := fun p => p.1.val + sec.hom p.2
        invFun := fun v =>
          (⟨v - sec.hom (W.mkQ v), (Submodule.Quotient.mk_eq_zero W).mp (by
              rw [← W.mkQ_apply, map_sub, hsec, sub_self])⟩, W.mkQ v)
        map_add' := fun p q => by
          rw [Prod.fst_add, Submodule.coe_add, Prod.snd_add, map_add, add_add_add_comm]
        map_smul' := fun c p => by
          rw [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, map_smul, RingHom.id_apply,
            smul_add]
        left_inv := fun ⟨⟨w, hw⟩, q⟩ => by
          have hmk : W.mkQ (w + sec.hom q) = q := by
            rw [map_add, W.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add, hsec q]
          ext
          · dsimp only
            rw [hmk, add_sub_cancel_right]
          · exact hmk
        right_inv := fun v => sub_add_cancel v (sec.hom (W.mkQ v)) }
    have he : ∀ (w : W) (q : V ⧸ W), e (ΦW w, ΦQ q) = Φ (e (w, q)) := fun w q => by
      have hsec_frob : sec.hom (ΦQ q) = Φ (sec.hom q) := sec.hom_frobenius q
      dsimp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_add, hsec_frob]
      rfl
    exact ⟨DW.prodEquiv DQ e he⟩

/-- **Equal-characteristic Dieudonné–Manin classification.** Over `k((X))` with `k` algebraically
closed of characteristic `p` and `σ = coefficientFrobenius p f` (`f > 0`), every finite isocrystal
admits a coprime cyclic slope decomposition, and the multiset of slopes is uniquely determined. -/
theorem dieudonneManinEqualChar (p : ℕ) [Fact p.Prime] (f : ℕ+)
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    (V : Type*) [AddCommGroup V] [Module (LaurentSeries k) V]
    [FiniteDimensional (LaurentSeries k) V]
    (Φ : V →ₛₗ[(LaurentSeries.coefficientFrobenius (k := k) p f :
      k⸨X⸩ →+* k⸨X⸩)] V)
    (hΦ : Function.Bijective Φ) :
    ∃ D : CyclicSlopeDecomposition Φ (HahnSeries.single 1 1 : k⸨X⸩),
      ∀ D' : CyclicSlopeDecomposition Φ (HahnSeries.single 1 1 : k⸨X⸩),
        D.slopes = D'.slopes := by
  obtain ⟨D⟩ := exists_cyclicSlopeDecomposition p f k (Module.finrank k⸨X⸩ V) V rfl Φ hΦ
  have hX_ne : (single 1 (1 : k) : k⸨X⸩) ≠ 0 := single_ne_zero one_ne_zero
  have hvX : Valued.v (single 1 (1 : k) : k⸨X⸩) ≠ 1 := by
    rw [LaurentSeries.valuation_eq_exp_neg_order hX_ne, order_single one_ne_zero]
    rw [← WithZero.exp_zero]
    exact WithZero.exp_injective.ne (by norm_num)
  have hσX : LaurentSeries.coefficientFrobenius (k := k) p f (single 1 1) = single 1 1 := by
    simp
  have hv : ∀ x : k⸨X⸩, Valued.v (LaurentSeries.coefficientFrobenius (k := k) p f x) =
      Valued.v x := fun x => by
    simp [LaurentSeries.coe_coefficientFrobenius]
  exact ⟨D, fun D' => D.slopes_eq hv hX_ne hvX hσX D'⟩

end CyclicVector

end TauCeti
