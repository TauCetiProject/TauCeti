/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.KoszulComplex.Basic
public import TauCeti.RingTheory.KoszulComplex.Presentation
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Koszul complexes of weakly regular sequences

For a weakly regular sequence `x = (x₁, …, xₙ)` in a commutative ring `R`, the Koszul complex
`K(x)` is acyclic in positive degrees: `Hₖ(K(x)) = 0` for `k > 0`. Together with
`H₀(K(x)) ≃ R ⧸ (x₁, …, xₙ)` (`TauCeti.koszulComplex.homologyZeroEquivSpan`), this says that the
complex of finite free modules `K(x)ₖ = ⋀ᵏ Rⁿ` resolves `R ⧸ (x₁, …, xₙ)`.

The proof adjoins one element at a time. For a linear functional `φ : M → R` and `x : R`, the
functional `(m, r) ↦ φ(m) + r x` on `M × R` has a Koszul complex, written `K(φ, x)`: the Koszul
complex of `φ` with `x` adjoined. Writing `e = (0, 1)`, every element of `⋀ᵏ⁺¹ (M × R)` is
uniquely `a + e ∧ b` with `a ∈ ⋀ᵏ⁺¹ M` and `b ∈ ⋀ᵏ M`, and the Koszul differential is
`d(a + e ∧ b) = (d a + x b) - e ∧ d b`. Hence a cycle `a + e ∧ b` of `K(φ, x)` has `d b = 0` and
`x b = -d a`. If `K(φ)` is exact at `⋀ᵏ⁺¹ M` and `b` is a boundary, then `a + e ∧ b` is a
boundary. In degree `k + 2` the cycle `b` is a boundary when `Hₖ₊₁(K(φ)) = 0`; in degree one,
`x b ∈ φ(M)` forces `b ∈ φ(M)` when `x` is a nonzerodivisor on `R ⧸ φ(M) ≃ H₀(K(φ))`. For a
weakly regular sequence, induction on its length provides these hypotheses: the higher homology
of the shorter sequence vanishes, and the last element is a nonzerodivisor on its zeroth homology
`R ⧸ (x₁, …, xₙ₋₁)`.

For a functional on a free module of infinite rank, each cycle lies in the exterior power of the
span of finitely many basis vectors, so exactness reduces to the finite case.

## Main declarations

* `TauCeti.exact_koszulDifferential_coprod_succ`: if `Hₖ₊₂(K(φ))` and `Hₖ₊₁(K(φ))` both vanish,
  then adjoining any element `x` to `φ` gives `Hₖ₊₂(K(φ, x)) = 0`.
* `TauCeti.exact_koszulDifferential_coprod_zero`: if `H₁(K(φ))` vanishes and `x` is a
  nonzerodivisor on `R ⧸ φ(M)`, then `H₁(K(φ, x)) = 0`.
* `TauCeti.koszulComplex.exactAt_of_isWeaklyRegular`: **the Koszul complex of a weakly regular
  sequence is acyclic in positive degrees.**
* `Module.Basis.exact_koszulDifferential_of_forall_exists_isWeaklyRegular`: the version for a
  functional on a free module of any rank, when every finite set of basis vectors is contained in a
  finite list along which the values are weakly regular.
* `TauCeti.koszulRelations_eq_ker_of_isWeaklyRegular`: in degree one, the relations among the
  terms of a weakly regular sequence are the Koszul relations `xᵢ eⱼ - xⱼ eᵢ`;
  `TauCeti.exists_eq_sum_sub_mul_of_sum_mul_eq_zero` writes this out in coordinates.

## References

* [The Stacks Project, Tags 0628 and 062F](https://stacks.math.columbia.edu/tag/062F)
-/

public section

noncomputable section

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

section Adjoin

/-! ### Adjoining one element to a linear functional -/

variable (φ : Module.Dual R M) (x : R)

/-- Writing a cycle `z` of `K(φ, x)` of degree `k + 1` as `a + e ∧ b`, if `b` is a boundary of
`K(φ)` and `K(φ)` is exact at `⋀ᵏ⁺¹ M`, then `z` is a boundary. -/
private theorem mem_range_koszulDifferential_coprod (k : ℕ)
    (hex : Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k))
    (z : ⋀[R]^(k + 1) (M × R))
    (hz : koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) k z = 0)
    (hb : exteriorPower.map k (LinearMap.fst R M R)
      (koszulDifferential (LinearMap.snd R M R) k z) ∈ LinearMap.range (koszulDifferential φ k)) :
    z ∈ LinearMap.range
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1)) := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨u, hu⟩ := (hex (exteriorPower.map (k + 1) (LinearMap.fst R M R) z + x • c)).1 (by
    rw [map_add, map_smul, hc, ← map_fst_koszulDifferential_coprod, hz, map_zero])
  refine ⟨exteriorPower.map (k + 2) (LinearMap.inl R M R) u -
    ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) (k + 1)
      (exteriorPower.map (k + 1) (LinearMap.inl R M R) c), Subtype.ext ?_⟩
  have hu' := congrArg Subtype.val hu
  have hc' := congrArg Subtype.val hc
  simp only [coe_koszulDifferential_apply, exteriorPower.coe_map, Submodule.coe_add,
    Submodule.coe_smul] at hu' hc'
  simp only [coe_koszulDifferential_apply, Submodule.coe_sub, exteriorPower.coe_map,
    ExteriorAlgebra.coe_wedgeLeft_apply, map_sub, ExteriorAlgebra.contractLeft_coprod_map_inl,
    ExteriorAlgebra.contractLeft_coprod_ι_inr_mul, hu', hc', map_add, map_smul]
  conv_rhs => rw [← ExteriorAlgebra.map_inl_map_fst_add_ι_inr_mul_contractLeft_snd
    (z : ExteriorAlgebra R (M × R))]
  abel

/-- **Adjoining an element preserves higher acyclicity.** If the Koszul complex `K(φ)` is exact
at `⋀ᵏ⁺² M` and at `⋀ᵏ⁺¹ M`, then for every `x : R` the Koszul complex `K(φ, x)` of the functional
`(m, r) ↦ φ(m) + r x` on `M × R` is exact at `⋀ᵏ⁺² (M × R)`. -/
theorem exact_koszulDifferential_coprod_succ (k : ℕ)
    (h₁ : Function.Exact (koszulDifferential φ (k + 2)) (koszulDifferential φ (k + 1)))
    (h₀ : Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k)) :
    Function.Exact (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 2))
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) (k + 1)) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential _ (k + 1)) fun z hz ↦
    mem_range_koszulDifferential_coprod φ x (k + 1) h₁ z hz ((h₀ _).1 ?_)
  have hz' := congrArg Subtype.val hz
  simp only [coe_koszulDifferential_apply, ZeroMemClass.coe_zero] at hz'
  refine Subtype.ext ?_
  simp only [coe_koszulDifferential_apply, exteriorPower.coe_map,
    ExteriorAlgebra.contractLeft_map_fst_contractLeft_snd φ x, hz', map_zero, neg_zero,
    ZeroMemClass.coe_zero]

/-- **Adjoining a nonzerodivisor preserves acyclicity in degree one.** If the Koszul complex
`K(φ)` is exact at `⋀¹ M` and `x` is a nonzerodivisor on `R ⧸ φ(M) ≃ H₀(K(φ))`, then the Koszul
complex `K(φ, x)` of the functional `(m, r) ↦ φ(m) + r x` on `M × R` is exact at `⋀¹ (M × R)`. -/
theorem exact_koszulDifferential_coprod_zero (hx : IsSMulRegular (R ⧸ LinearMap.range φ) x)
    (h₀ : Function.Exact (koszulDifferential φ 1) (koszulDifferential φ 0)) :
    Function.Exact (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) 1)
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) 0) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential _ 0) fun z hz ↦
    mem_range_koszulDifferential_coprod φ x 0 h₀ z hz ?_
  set b := exteriorPower.map 0 (LinearMap.fst R M R)
    (koszulDifferential (LinearMap.snd R M R) 0 z)
  have hxb : x • b ∈ LinearMap.range (koszulDifferential φ 0) :=
    ⟨-exteriorPower.map 1 (LinearMap.fst R M R) z, by
      rw [map_neg, neg_eq_iff_add_eq_zero, ← map_fst_koszulDifferential_coprod, hz, map_zero]⟩
  have hrange := map_zeroEquiv_range_koszulDifferential_zero φ
  have h₁ : exteriorPower.zeroEquiv R M b ∈ LinearMap.range φ := by
    refine (isSMulRegular_on_quot_iff_lsmul_comap_le _ _).1 hx ?_
    rw [Submodule.mem_comap, LinearMap.lsmul_apply, ← map_smul, ← hrange]
    exact Submodule.mem_map_of_mem hxb
  rw [← hrange] at h₁
  obtain ⟨y, hy, hyb⟩ := h₁
  rwa [← (exteriorPower.zeroEquiv R M).injective hyb]

end Adjoin

namespace koszulComplex

/-- **The Koszul complex of a weakly regular sequence is acyclic in positive degrees**: if
`x = (x₀, …, xₙ₋₁)` is a weakly regular sequence in `R`, then `Hₖ₊₁(K(x)) = 0` for every `k`.
With `homologyZeroEquivSpan`, the complex of finite free modules `K(x)` resolves
`R ⧸ (x₀, …, xₙ₋₁)`. -/
theorem exactAt_of_isWeaklyRegular {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) (k : ℕ) :
    (koszulComplex (Fintype.linearCombination R x)).ExactAt (k + 1) := by
  rw [exactAt_succ_iff]
  induction n generalizing k with
  | zero => exact exact_koszulDifferential_of_subsingleton k
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hx
    obtain ⟨hx₁, hx₂⟩ := hx
    set x' : Fin n → R := fun i ↦ x i.castSucc
    have hrange : (Ideal.ofList (List.ofFn x') • ⊤ : Submodule R R) =
        LinearMap.range (Fintype.linearCombination R x') := by
      rw [Fintype.range_linearCombination, smul_eq_mul, Ideal.mul_top, Ideal.ofList_ofFn]
    rw [hrange] at hx₂
    have hexact : ∀ k, Function.Exact
        (koszulDifferential ((Fintype.linearCombination R x').coprod
          (LinearMap.toSpanSingleton R R (x (Fin.last n)))) (k + 1))
        (koszulDifferential ((Fintype.linearCombination R x').coprod
          (LinearMap.toSpanSingleton R R (x (Fin.last n)))) k)
    | 0 => exact_koszulDifferential_coprod_zero _ _ hx₂ (ih x' hx₁ 0)
    | k + 1 => exact_koszulDifferential_coprod_succ _ _ k (ih x' hx₁ (k + 1)) (ih x' hx₁ k)
    refine exact_koszulDifferential_of_retract
      ((LinearMap.pi fun i : Fin n ↦ LinearMap.proj i.castSucc).prod
        (LinearMap.proj (Fin.last n)))
      (LinearMap.pi fun i : Fin (n + 1) ↦ Fin.lastCases (LinearMap.snd R (Fin n → R) R)
        (fun j ↦ LinearMap.proj j ∘ₗ LinearMap.fst R (Fin n → R) R) i) ?_ ?_ k (hexact k)
    · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    · ext v
      · simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, x']
      · simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc]

end koszulComplex

/-- **Exactness of the Koszul complex in any rank.** Let `φ` be a functional on a module `M` with
basis `b`. Suppose that every finite set of indices is contained in a finite list `l` such that the
values `φ (b i)`, for `i` in `l`, form a weakly regular sequence. Then the Koszul complex of `φ` is
exact in positive degrees. For an infinite sequence of values it is enough that the initial segments
are weakly regular. -/
theorem _root_.Module.Basis.exact_koszulDifferential_of_forall_exists_isWeaklyRegular {ι : Type*}
    {φ : Module.Dual R M} (b : Module.Basis ι R M)
    (hb : ∀ s : Finset ι, ∃ l : List ι, (∀ i ∈ s, i ∈ l) ∧
      RingTheory.Sequence.IsWeaklyRegular R (l.map (φ ∘ b))) (k : ℕ) :
    Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k) := by
  classical
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential φ k) fun z hz ↦ ?_
  -- `z` comes from the span of finitely many basis vectors, with indices in `s`.
  obtain ⟨W, hW, hzW⟩ := exteriorPower.exists_finite_mem_range_map z
  obtain ⟨t, rfl⟩ := Module.Finite.iff_fg.1 hW
  let s : Finset ι := t.biUnion fun m ↦ (b.repr m).support
  let f : (s → R) →ₗ[R] M := Fintype.linearCombination R fun i ↦ b i
  have hWf : LinearMap.range (Submodule.span R (t : Set M)).subtype ≤ LinearMap.range f := by
    rw [Submodule.range_subtype, Fintype.range_linearCombination, Submodule.span_le]
    refine fun m hm ↦ Submodule.span_mono ?_ (b.mem_span_repr_support m)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, Finset.mem_biUnion.2 ⟨m, hm, hi⟩⟩, rfl⟩
  obtain ⟨y, rfl⟩ := exteriorPower.range_map_le_range_map hWf hzW
  -- `f` is split injective, so `y` is a cycle.
  have hf : Function.Injective (exteriorPower.map k f) :=
    exteriorPower.map_injective (LinearMap.pi fun i ↦ b.coord i) <| by
      ext i j
      simp [f, Finsupp.single_apply, Pi.single_apply]
  rw [koszulDifferential_map, map_eq_zero_iff _ hf] at hz
  -- `f` factors through the free module on a list `l` with weakly regular values, where the image
  -- of `y` is a boundary.
  obtain ⟨l, hl, hreg⟩ := hb s
  choose j hj using fun i : s ↦ List.get_of_mem (hl i i.property)
  let g : (s → R) →ₗ[R] Fin l.length → R := Fintype.linearCombination R fun i ↦ Pi.single (j i) 1
  let h : (Fin l.length → R) →ₗ[R] M := Fintype.linearCombination R (b ∘ l.get)
  have hg : h ∘ₗ g = f := by
    ext i
    simp [f, g, h, ← hj i]
  have hφ : φ ∘ₗ h = Fintype.linearCombination R (φ ∘ b ∘ l.get) := by
    ext i
    simp [h]
  have hex := (koszulComplex.exactAt_succ_iff _ k).1
    (koszulComplex.exactAt_of_isWeaklyRegular (φ ∘ b ∘ l.get)
      (by simpa [← Function.comp_assoc, ← List.map_ofFn] using hreg) k)
  rw [← hφ] at hex
  obtain ⟨x, hx⟩ := (hex (exteriorPower.map (k + 1) g y)).1 <| by
    rw [koszulDifferential_map, LinearMap.comp_assoc, hg, hz, map_zero]
  refine ⟨exteriorPower.map (k + 2) h x, ?_⟩
  rw [koszulDifferential_map, hx, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hg]

/-! ### The first Koszul homology -/

/-- **The relations among a weakly regular sequence are the Koszul relations**: if
`x = (x₀, …, xₙ₋₁)` is weakly regular, a vector `y` with `∑ᵢ yᵢ xᵢ = 0` is a combination of the
Koszul relations `xᵢ eⱼ - xⱼ eᵢ`. This is `H₁(K(x)) = 0`. -/
theorem koszulRelations_eq_ker_of_isWeaklyRegular {n : ℕ} (x : Fin n → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    koszulRelations (Fintype.linearCombination R x) =
      LinearMap.ker (Fintype.linearCombination R x) := by
  refine le_antisymm (koszulRelations_le_ker _) fun y hy ↦ ?_
  have hex := (koszulComplex.exactAt_succ_iff _ 0).1
    (koszulComplex.exactAt_of_isWeaklyRegular x hx 0)
  obtain ⟨w, hw⟩ := (hex ((exteriorPower.oneEquiv R _).symm y)).1 (by
    rw [koszulDifferential_zero_oneEquiv_symm, LinearMap.mem_ker.1 hy, zero_smul])
  rw [koszulRelations_def]
  exact ⟨w, by simp [hw]⟩

/-- **Relations among a weakly regular sequence, in coordinates.** Let `x` be a family indexed by a
finite type `ι` which, enumerated by `e`, is a weakly regular sequence. If `∑ᵢ yᵢ xᵢ = 0`, then
there are `cᵢⱼ` with `yⱼ = ∑ᵢ (cᵢⱼ - cⱼᵢ) xᵢ` for every `j`: `y` is the combination
`∑ᵢⱼ cᵢⱼ (xᵢ eⱼ - xⱼ eᵢ)` of Koszul relations. -/
theorem exists_eq_sum_sub_mul_of_sum_mul_eq_zero {ι : Type*} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι)
    {x : ι → R} (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn (x ∘ e))) {y : ι → R}
    (hy : ∑ i, y i * x i = 0) :
    ∃ c : ι → ι → R, ∀ j, y j = ∑ i, (c i j - c j i) * x i := by
  classical
  have hmem : y ∘ e ∈ koszulRelations (Fintype.linearCombination R (x ∘ e)) := by
    rw [koszulRelations_eq_ker_of_isWeaklyRegular _ hx, LinearMap.mem_ker,
      Fintype.linearCombination_apply]
    simpa only [Function.comp_apply, smul_eq_mul, e.sum_comp fun i ↦ y i * x i] using hy
  rw [koszulRelations_eq_span_of_span_eq_top _ _ (Pi.basisFun R (Fin n)).span_eq] at hmem
  -- the vectors `z` with `z ∘ e.symm` of the required form are a submodule containing the
  -- elementary Koszul relations
  suffices h : ∀ z ∈ Submodule.span R {w | ∃ a b, Fintype.linearCombination R (x ∘ e)
      (Pi.basisFun R (Fin n) a) • Pi.basisFun R (Fin n) b - Fintype.linearCombination R (x ∘ e)
        (Pi.basisFun R (Fin n) b) • Pi.basisFun R (Fin n) a = w},
      ∃ c : ι → ι → R, ∀ j, z (e.symm j) = ∑ i, (c i j - c j i) * x i by
    simpa using h _ hmem
  intro z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, b, rfl⟩ := hw
    refine ⟨fun i j ↦ if i = e a then (if j = e b then 1 else 0) else 0, fun j ↦ ?_⟩
    simp only [Pi.basisFun_apply, Fintype.linearCombination_apply_single, Function.comp_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e.symm_apply_eq]
    split_ifs <;> simp_all
  | zero => exact ⟨0, by simp⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨c₁ + c₂, fun j ↦ ?_⟩
    simp only [Pi.add_apply, hc₁, hc₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  | smul r z _ h =>
    obtain ⟨c, hc⟩ := h
    refine ⟨r • c, fun j ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end TauCeti
