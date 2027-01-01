/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.FieldTheory.Frobenius.FixedPoints
import TauCeti.FieldTheory.Frobenius.SepClosed
import TauCeti.LinearAlgebra.LinearMap.Semiconj
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.RingTheory.LocalRing.ResidueField.Semilinear

/-!
# Fixed vectors of semilinear maps over a complete local ring

Let `O` be a local ring with finitely generated maximal ideal `𝔪` and separably closed residue
field `k` of characteristic `p`, and let `φ : O → O` be a ring endomorphism which lifts the
`p ^ f`-power Frobenius of `k`, with `f ≠ 0`. Let `M` be a finite `𝔪`-adically complete `O`-module
and `Ψ : M → M` a `φ`-semilinear map.

The reduction of `Ψ` modulo `𝔪` is Frobenius-semilinear over `k`, so the equation `Ψ x - x = y`
has a solution for it, and the same holds for the restriction of `Ψ` to each `𝔪 ^ n M`. Successive
approximation then gives two consequences for `M`: the map `Ψ - 1` is surjective, and fixed vectors
lift from the reduction. If the range of `Ψ` spans `M`, then the fixed vectors of the reduction span
by Lang's lemma, and by Nakayama's lemma the fixed vectors of `Ψ` span `M`. If `k` is algebraically
closed, then `Ψ` has a fixed vector outside `𝔪 M` as soon as some vector stays outside `𝔪 M` under
all iterates of `Ψ`. In this last statement `Ψ` is not assumed to be injective, nor bijective modulo
`𝔪`; the hypothesis says exactly that its reduction is not nilpotent.

## Main results

* `LinearMap.surjective_sub_id_of_residue_eq_pow`: `x ↦ Ψ x - x` is surjective.
* `LinearMap.surjOn_sub_id_pow_smul_top_of_residue_eq_pow`: `x ↦ Ψ x - x` maps `𝔪 ^ n M` onto
  itself, so that `Ψ x - x = y` has a solution in the same step of the filtration as `y`.
* `LinearMap.surjective_sub_id_of_residue_pow_eq`: `x ↦ Ψ x - x` is also surjective if `φ` lifts the
  inverse of the `p ^ f`-power Frobenius.
* `LinearMap.surjOn_sub_id_of_mapsTo`, `LinearMap.surjOn_sub_id_of_subset_image`: `x ↦ Ψ x - x` maps
  a finite complete submodule `Λ` of a larger module onto a set containing `Λ`, if `Ψ` maps `Λ` into
  itself, or if `φ` is bijective, `Ψ` is injective and `Λ` is contained in the image of `Λ`.
* `LinearMap.surjOn_sub_id_span_of_apply_eq_smul`: if `Ψ` permutes finitely many vectors up to
  scalars, then `x ↦ Ψ x - x` maps the span of suitable multiples of them onto their span.
* `LinearMap.surjOn_add_sub_id_of_surjOn_sub_id`: if `x ↦ Ψ x - x` maps a finitely generated
  submodule `Λ` onto a set containing `Λ`, then so does `x ↦ Ψ x + C (Ψ x) - x` for a linear map `C`
  with `C Λ ⊆ π Λ`, where `φ` fixes `π`. This holds over any Noetherian ring which is `(π)`-adically
  complete.
* `LinearMap.exists_isFixedPt_sub_mem_of_sub_mem`: every fixed vector of the reduction of `Ψ` modulo
  `𝔪` lifts to a fixed vector of `Ψ`.
* `LinearMap.span_fixedPoints_eq_top_of_residue_eq_pow`: if the range of `Ψ` spans `M`, then the
  fixed vectors span `M`.
* `LinearMap.exists_basis_isFixedPt_of_residue_eq_pow`: if moreover `M` is flat, then it has a basis
  of fixed vectors.

For an algebraically closed residue field:

* `LinearMap.exists_isFixedPt_notMem_of_iterate_notMem`: `Ψ` has a fixed vector outside `𝔪 M` if
  some vector stays outside `𝔪 M` under every iterate of `Ψ`.
* `LinearMap.exists_isFixedPt_mem_notMem_of_mapsTo`: the same for a finite complete submodule `Λ`
  of a larger module which `Ψ` maps into itself, for instance a lattice in a vector space.

## References

* N. M. Katz, *Slope filtration of F-crystals*, Astérisque 63 (1979), 113–163, for fixed vectors
  of the unit-root part of an `F`-crystal over a perfect field.
* K. S. Kedlaya, *p-adic Differential Equations*, Cambridge University Press, 2010, Theorem 14.6.3
  and Proposition 19.1.5, for the basis of fixed vectors of a unit-root Frobenius module.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1, for the same basis.
-/

public section

open Function IsLocalRing Submodule

namespace LinearMap

variable {O M : Type*} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M]
  {p f : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] {φ : O →+* O}

/-- A lift of the `p ^ f`-power Frobenius induces `iterateFrobenius` on the residue field. -/
private theorem residue_eq_iterateFrobenius (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    (x : O) : residue O (φ x) = _root_.iterateFrobenius (ResidueField O) p f (residue O x) := by
  rw [hφ, _root_.iterateFrobenius_def]

section Approximation

/-- `Ψ - 1` is surjective modulo `𝔪` if it is so for the reduction of `Ψ`. -/
private theorem exists_sub_mem_smul_top {τ : ResidueField O →+* ResidueField O}
    (hφ : ∀ x, residue O (φ x) = τ (residue O x)) (Ψ : M →ₛₗ[φ] M)
    (h : Surjective fun x ↦ Ψ.mapResidueField hφ x - x) (y : M) :
    ∃ x, y - (Ψ x - x) ∈ (maximalIdeal O • ⊤ : Submodule O M) := by
  have hF := Ψ.semiconj_mkQ_mapResidueField hφ
  obtain ⟨x, hx⟩ := h (mkQ _ y)
  obtain ⟨x, rfl⟩ := mkQ_surjective _ x
  refine ⟨x, ?_⟩
  rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sub, hF x, sub_eq_zero]
  exact hx.symm

variable [Module.Finite O M] [IsAdicComplete (maximalIdeal O) M]

/-- Successive approximation: `Ψ - 1` maps `𝔪 ^ n M` onto itself if `F - 1` is surjective for every
semilinear endomorphism `F` of a finite-dimensional space over the residue field. -/
private theorem surjOn_sub_id_pow_smul_top {τ : ResidueField O →+* ResidueField O}
    (h𝔪 : (maximalIdeal O).FG) (hφ : ∀ x, residue O (φ x) = τ (residue O x)) (Ψ : M →ₛₗ[φ] M)
    (h : ∀ (N : Submodule O M) [Module.Finite O N]
      (F : (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) →ₛₗ[τ] _), Surjective fun x ↦ F x - x)
    (n : ℕ) :
    Set.SurjOn (fun x => Ψ x - x) (maximalIdeal O ^ n • ⊤ : Submodule O M)
      (maximalIdeal O ^ n • ⊤ : Submodule O M) := by
  have hΨ (m : ℕ) : (maximalIdeal O ^ m • ⊤ : Submodule O M) ≤
      (maximalIdeal O ^ m • ⊤ : Submodule O M).comap Ψ :=
    pow_smul_top_le_comap_pow_smul_topₛₗ (map_maximalIdeal_le_of_residue_eq hφ) Ψ m
  let P : M →ₗ[ℤ] M := (Ψ.toAddMonoidHom - AddMonoidHom.id M).toIntLinearMap
  have hP (x : M) : P x = Ψ x - x := by simp [P]
  have hF := ((TauCeti.isCompleteFiltration_pow_smul_top (M := M)
    (maximalIdeal O)).comp_add_right n).restrictScalars ℤ
  have h := hF.surjOn hF.eq_zero_of_forall_mem P
    (fun m x hx => by
      rw [restrictScalars_mem] at hx
      rw [mem_comap, hP, restrictScalars_mem]
      exact sub_mem (mem_comap.1 (hΨ (m + n) hx)) hx) fun m z hz => ?_
  · simp only [Nat.zero_add] at h
    exact h.congr fun x _ => hP x
  -- apply surjectivity modulo `𝔪` to the restriction of `Ψ` to `𝔪 ^ (m + n) M`
  rw [restrictScalars_mem] at hz
  have : Module.Finite O (maximalIdeal O ^ (m + n) • ⊤ : Submodule O M) :=
    Module.Finite.iff_fg.2 (Submodule.FG.smul h𝔪.pow Module.Finite.fg_top)
  obtain ⟨x, hx⟩ := exists_sub_mem_smul_top hφ (Ψ.restrict (hΨ (m + n))) (h _ _) ⟨z, hz⟩
  refine ⟨x, x.property, ?_⟩
  have := mem_map_of_mem (f := (maximalIdeal O ^ (m + n) • ⊤ : Submodule O M).subtype) hx
  rw [map_smul'', Submodule.map_top, range_subtype, ← mul_smul, ← pow_succ'] at this
  rw [restrictScalars_mem, Nat.add_right_comm, hP]
  simpa only [subtype_apply, Submodule.coe_sub, coe_restrict_apply] using this

end Approximation

variable [Module.Finite O M]

section IsSepClosed

variable [IsSepClosed (ResidueField O)] [IsAdicComplete (maximalIdeal O) M]

/-- **Surjectivity of `Ψ - 1` on each step of the filtration.** Let `O` be a local ring with
finitely generated maximal ideal `𝔪` and separably closed residue field of characteristic `p`,
and let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. For
every `φ`-semilinear endomorphism `Ψ` of a finite `𝔪`-adically complete `O`-module `M` and every
`n`, each `y ∈ 𝔪 ^ n M` is of the form `Ψ x - x` with `x ∈ 𝔪 ^ n M`. -/
theorem surjOn_sub_id_pow_smul_top_of_residue_eq_pow (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) (n : ℕ) :
    Set.SurjOn (fun x => Ψ x - x) (maximalIdeal O ^ n • ⊤ : Submodule O M)
      (maximalIdeal O ^ n • ⊤ : Submodule O M) :=
  surjOn_sub_id_pow_smul_top h𝔪 (residue_eq_iterateFrobenius hφ) Ψ
    (fun _ _ ↦ surjective_sub_id_iterateFrobenius hf) n

/-- **Surjectivity of `Ψ - 1`.** Let `O` be a local ring with finitely generated maximal ideal `𝔪`
and separably closed residue field of characteristic `p`, and let `φ` be an endomorphism of `O`
which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. For every `φ`-semilinear endomorphism `Ψ` of
a finite `𝔪`-adically complete `O`-module, `x ↦ Ψ x - x` is surjective. -/
theorem surjective_sub_id_of_residue_eq_pow (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) :
    Surjective fun x => Ψ x - x := by
  simpa [Set.surjOn_univ] using
    surjOn_sub_id_pow_smul_top_of_residue_eq_pow h𝔪 hf hφ Ψ 0

/-- **Surjectivity of `Ψ - 1`, for a lift of the inverse of the Frobenius.** Let `O` be a local ring
with finitely generated maximal ideal `𝔪` and separably closed residue field of characteristic `p`,
and let `φ` be an endomorphism of `O` whose reduction is inverse to the `p ^ f`-power Frobenius,
with `f ≠ 0`. For every `φ`-semilinear endomorphism `Ψ` of a finite `𝔪`-adically complete
`O`-module, `x ↦ Ψ x - x` is surjective. -/
theorem surjective_sub_id_of_residue_pow_eq (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) ^ p ^ f = residue O x) (Ψ : M →ₛₗ[φ] M) :
    Surjective fun x => Ψ x - x := by
  have : IsLocalHom φ := ⟨fun x hx ↦ by
    rw [← residue_ne_zero_iff_isUnit] at hx ⊢
    rw [← hφ]
    exact pow_ne_zero _ hx⟩
  simpa [Set.surjOn_univ] using surjOn_sub_id_pow_smul_top h𝔪 (τ := ResidueField.map φ)
    (fun x ↦ (ResidueField.map_residue φ x).symm) Ψ
    (fun _ _ ↦ surjective_sub_id_of_pow_eq hf fun c ↦ by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [ResidueField.map_residue, hφ]) 0

/-- **Surjectivity of `Ψ - 1` on a stable submodule.** Let `O` be a local ring with finitely
generated maximal ideal `𝔪` and separably closed residue field of characteristic `p`, and let `φ` be
an endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. If a `φ`-semilinear
endomorphism `Ψ` of an `O`-module maps a finitely generated `𝔪`-adically complete submodule `Λ` into
itself, then `x ↦ Ψ x - x` maps `Λ` onto itself. -/
theorem surjOn_sub_id_of_mapsTo {E : Type*} [AddCommGroup E] [Module O E]
    (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    (Ψ : E →ₛₗ[φ] E) {Λ : Submodule O E} [IsAdicComplete (maximalIdeal O) Λ] (hΛ : Λ.FG)
    (hΨ : Set.MapsTo Ψ Λ Λ) : Set.SurjOn (fun x ↦ Ψ x - x) Λ Λ := by
  have : Module.Finite O Λ := .iff_fg.2 hΛ
  intro y hy
  obtain ⟨x, hx⟩ := surjective_sub_id_of_residue_eq_pow h𝔪 hf hφ
    (Ψ.restrict fun _ hx ↦ hΨ hx) ⟨y, hy⟩
  exact ⟨x, x.property, by simpa using congrArg Subtype.val hx⟩

/-- **Surjectivity of `Ψ - 1` on a submodule which `Ψ` expands.** Let `O` be a local ring with
finitely generated maximal ideal `𝔪` and separably closed residue field of characteristic `p`, and
let `φ` be an automorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. If an
injective `φ`-semilinear endomorphism `Ψ` of an `O`-module maps a finitely generated `𝔪`-adically
complete submodule `Λ` onto a set containing `Λ`, then every `y ∈ Λ` is of the form `Ψ x - x` with
`x ∈ Λ`. -/
theorem surjOn_sub_id_of_subset_image {E : Type*} [AddCommGroup E] [Module O E]
    (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    (hφ' : Bijective φ) {Ψ : E →ₛₗ[φ] E} (hΨ : Injective Ψ) {Λ : Submodule O E}
    [IsAdicComplete (maximalIdeal O) Λ] (hΛ : Λ.FG) (hΨΛ : (Λ : Set E) ⊆ Ψ '' Λ) :
    Set.SurjOn (fun x ↦ Ψ x - x) Λ Λ := by
  have : Module.Finite O Λ := .iff_fg.2 hΛ
  -- the inverse of `Ψ` maps `Λ` into itself, and it is semilinear for the inverse of `φ`
  let e : O ≃+* O := .ofBijective φ hφ'
  have he (c : O) : φ (e.symm c) = c :=
    (RingEquiv.ofBijective_apply φ hφ' _).symm.trans (e.apply_symm_apply c)
  choose θ hθ using fun y : Λ ↦ hΨΛ y.property
  let Θ : Λ →ₛₗ[(e.symm : O →+* O)] Λ :=
    { toFun y := ⟨θ y, (hθ y).1⟩
      map_add' x y := Subtype.ext <| hΨ <| by simp [(hθ _).2]
      map_smul' c x := Subtype.ext <| hΨ <| by simp [(hθ _).2, he] }
  -- the equation `Ψ x - x = y` reads `Ψ⁻¹ x - x = -Ψ⁻¹ y`
  intro y hy
  obtain ⟨x, hx⟩ := surjective_sub_id_of_residue_pow_eq h𝔪 hf
    (fun c ↦ by rw [← hφ, RingHom.coe_coe, he]) Θ (-Θ ⟨y, hy⟩)
  have h : θ x - x = -θ ⟨y, hy⟩ := by simpa [Θ] using congrArg Subtype.val hx
  have h := congrArg Ψ h
  rw [map_sub, map_neg, (hθ _).2, (hθ _).2] at h
  exact ⟨x, x.property, by beta_reduce; rw [← neg_sub, h, neg_neg]⟩

omit [Module.Finite O M] [IsAdicComplete (maximalIdeal O) M] in
/-- **Surjectivity of `Ψ - 1` on the span of permuted vectors.** Let `O` be a complete local
ring with finitely generated maximal ideal and separably closed residue field of characteristic `p`,
and let `φ` be an automorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ`
be a `φ`-semilinear endomorphism of an `O`-module with `Ψ (c' i • e i) = c i • e (τ i)` for a finite
family `e` of vectors, a permutation `τ` of the indices and scalars `c` and `c'`. Suppose that
`c' = 1` on a set `s` of indices which is stable under `τ`, and `c = 1` outside `s`. Then every
vector in the span of the `e i` is of the form `Ψ x - x` with `x` in the span of the `c' i • e i`.
-/
theorem surjOn_sub_id_span_of_apply_eq_smul {E ι : Type*} [AddCommGroup E] [Module O E] [Finite ι]
    [IsAdicComplete (maximalIdeal O) O] (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hφ' : Bijective φ) (Ψ : E →ₛₗ[φ] E)
    {e : ι → E} {c c' : ι → O} (τ : Equiv.Perm ι) {s : Set ι} (hs : ∀ i, τ i ∈ s ↔ i ∈ s)
    (he : ∀ i, Ψ (c' i • e i) = c i • e (τ i)) (hc' : ∀ i ∈ s, c' i = 1) (hc : ∀ i ∉ s, c i = 1) :
    Set.SurjOn (fun x ↦ Ψ x - x) (span O (Set.range fun i ↦ c' i • e i))
      (span O (Set.range e)) := by
  classical
  have := Fintype.ofFinite ι
  have : IsAdicComplete (maximalIdeal O) (ι → O) := .of_finite_projective _ _
  let φ' : O ≃+* O := .ofBijective φ hφ'
  have hφφ' (x : O) : φ (φ'.symm x) = x :=
    (RingEquiv.ofBijective_apply φ hφ' _).symm.trans (φ'.apply_symm_apply x)
  intro y hy
  obtain ⟨y, rfl⟩ := (mem_span_range_iff_exists_fun O).1 hy
  -- On `s` the coefficients of `x` solve an equation for a `φ`-semilinear map.
  let Ψ₁ : (ι → O) →ₛₗ[φ] (ι → O) :=
    { toFun a i := c (τ.symm i) * φ (a (τ.symm i))
      map_add' a b := funext fun i ↦ by simp [mul_add]
      map_smul' r a := funext fun i ↦ by simp [mul_left_comm] }
  obtain ⟨a, ha⟩ := surjective_sub_id_of_residue_eq_pow h𝔪 hf hφ Ψ₁ y
  have ha (i : ι) : φ (a i) * c i - a (τ i) = y (τ i) := by
    rw [mul_comm]
    simpa [Ψ₁] using congrFun ha (τ i)
  -- Outside `s` they solve one for a `φ⁻¹`-semilinear map.
  let Ψ₂ : (ι → O) →ₛₗ[(φ'.symm : O →+* O)] (ι → O) :=
    { toFun a i := φ'.symm (c' (τ i) * a (τ i))
      map_add' a b := funext fun i ↦ by simp [mul_add]
      map_smul' r a := funext fun i ↦ by simp [mul_left_comm] }
  obtain ⟨b, hb⟩ := surjective_sub_id_of_residue_pow_eq h𝔪 hf
    (fun x ↦ by rw [← hφ, RingHom.coe_coe, hφφ']) Ψ₂ fun i ↦ -φ'.symm (y (τ i))
  have hb (i : ι) : φ (b i) - b (τ i) * c' (τ i) = y (τ i) := by
    have h : φ'.symm (c' (τ i) * b (τ i)) - b i = -φ'.symm (y (τ i)) := congrFun hb i
    have h := congrArg φ h
    rw [map_sub, map_neg, hφφ', hφφ'] at h
    rw [← neg_sub, mul_comm, h, neg_neg]
  let z (i : ι) : O := if i ∈ s then a i else b i
  have hz (i : ι) : φ (z i) * c i - z (τ i) * c' (τ i) = y (τ i) := by
    by_cases hi : i ∈ s
    · simpa [z, hi, hs, hc' _ ((hs i).2 hi)] using ha i
    · simpa [z, hi, hs, hc i hi] using hb i
  refine ⟨∑ i, z i • c' i • e i, (mem_span_range_iff_exists_fun O).2 ⟨z, rfl⟩, ?_⟩
  beta_reduce
  rw [← Equiv.sum_comp τ fun i ↦ y i • e i, map_sum, ← Equiv.sum_comp τ fun i ↦ z i • c' i • e i,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smulₛₗ, he, ← hz, sub_smul, mul_smul, mul_smul]

omit [IsLocalRing O] [Fact p.Prime] [CharP (ResidueField O) p] [IsSepClosed (ResidueField O)]
  [Module.Finite O M] [IsAdicComplete (maximalIdeal O) M] in
/-- **Perturbation of `Ψ - 1`.** Let `O` be a Noetherian ring which is `(π)`-adically complete, let
`φ` be an endomorphism of `O` which fixes `π`, and let `Ψ` be a `φ`-semilinear endomorphism of an
`O`-module. Suppose that `x ↦ Ψ x - x` maps a finitely generated submodule `Λ` onto a set containing
`Λ`. If `C` is an `O`-linear endomorphism that maps `Λ` into `π Λ`, then every `y ∈ Λ` is of the
form `Ψ x + C (Ψ x) - x` with `x ∈ Λ`. The submodule `Λ` need not be stable under `Ψ`. -/
theorem surjOn_add_sub_id_of_surjOn_sub_id [IsNoetherianRing O] {π : O}
    [IsAdicComplete (Ideal.span {π}) O] (hφπ : φ π = π) (Ψ : M →ₛₗ[φ] M)
    {Λ : Submodule O M} (hΛ : Λ.FG) (hΨ : Set.SurjOn (fun x ↦ Ψ x - x) Λ Λ) (C : M →ₗ[O] M)
    (hC : ∀ x ∈ Λ, ∃ y ∈ Λ, C x = π • y) :
    Set.SurjOn (fun x ↦ Ψ x + C (Ψ x) - x) Λ Λ := by
  -- the equation is solved by successive approximation in the submodule of `x ∈ Λ` with `Ψ x ∈ Λ`
  let N : Submodule O M := Λ ⊓ Λ.comap Ψ
  have : Module.Finite O Λ := .iff_fg.2 hΛ
  have : Module.Finite O N := .of_injective (inclusion inf_le_left) (inclusion_injective _)
  have : IsAdicComplete (Ideal.span {π}) N := .of_finite _ _
  have : IsAdicComplete (Ideal.span {π}) Λ := .of_finite _ _
  let P : N →+ Λ := ((Ψ.toAddMonoidHom + C.toAddMonoidHom.comp Ψ.toAddMonoidHom - .id M).comp
    N.subtype.toAddMonoidHom).codRestrict Λ fun x ↦ by
      have hx : Ψ x ∈ Λ := mem_comap.1 x.property.2
      obtain ⟨y, hy, h⟩ := hC _ hx
      simpa [h] using sub_mem (add_mem hx (Λ.smul_mem π hy)) x.property.1
  have hP (x : N) : (P x : M) = Ψ x + C (Ψ x) - x := by simp [P]
  have h := P.surjective_of_forall_exists_sub_eq_smul (a := π) (b := π) (fun x ↦ ?_) fun z ↦ ?_
  · intro y hy
    obtain ⟨x, hx⟩ := h ⟨y, hy⟩
    exact ⟨x, x.property.1, (hP x).symm.trans (congrArg Subtype.val hx)⟩
  · ext
    simp only [hP, SetLike.val_smul, map_smulₛₗ, hφπ, RingHom.id_apply, smul_add, smul_sub]
  · obtain ⟨x, hx, hxz⟩ := hΨ z.property
    have hΨx : Ψ x = z + x := eq_add_of_sub_eq hxz
    obtain ⟨y, hy, h⟩ := hC (Ψ x) (hΨx ▸ add_mem z.property hx)
    refine ⟨⟨x, hx, mem_comap.2 (hΨx ▸ add_mem z.property hx)⟩, -⟨y, hy⟩, ?_⟩
    ext
    simp only [SetLike.val_smul, NegMemClass.coe_neg, AddSubgroupClass.coe_sub, hP, h]
    rw [hΨx]
    module

/-- **Fixed vectors lift from the reduction.** Let `O` be a local ring with finitely generated
maximal ideal `𝔪` and separably closed residue field of characteristic `p`, and let `φ` be an
endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a
`φ`-semilinear endomorphism of a finite `𝔪`-adically complete `O`-module `M`. If `w` is fixed by `Ψ`
modulo `𝔪 M`, then `Ψ` has a fixed vector congruent to `w` modulo `𝔪 M`. -/
theorem exists_isFixedPt_sub_mem_of_sub_mem (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) {w : M}
    (hw : Ψ w - w ∈ (maximalIdeal O • ⊤ : Submodule O M)) :
    ∃ x, IsFixedPt Ψ x ∧ x - w ∈ (maximalIdeal O • ⊤ : Submodule O M) := by
  -- correct `w` by an element of `𝔪 M`
  rw [← pow_one (maximalIdeal O)] at hw ⊢
  obtain ⟨u, hu, huw⟩ := surjOn_sub_id_pow_smul_top_of_residue_eq_pow h𝔪 hf hφ Ψ 1 hw
  refine ⟨w - u, ?_, by simpa using hu⟩
  rw [IsFixedPt, map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact huw.symm

/-- The reduction modulo `𝔪` maps the fixed vectors of `Ψ` onto the fixed vectors of its
reduction. -/
private theorem image_mkQ_fixedPoints (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) :
    (maximalIdeal O • ⊤ : Submodule O M).mkQ '' fixedPoints Ψ =
      fixedPoints (Ψ.mapResidueField (residue_eq_iterateFrobenius hφ)) := by
  have hF := Ψ.semiconj_mkQ_mapResidueField (residue_eq_iterateFrobenius hφ)
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx ↦ hx.map hF) fun w hw ↦ ?_
  obtain ⟨w, rfl⟩ := mkQ_surjective _ w
  rw [mem_fixedPoints, IsFixedPt, ← hF w, ← sub_eq_zero, ← map_sub, mkQ_apply,
    Quotient.mk_eq_zero] at hw
  obtain ⟨x, hx, hxw⟩ := exists_isFixedPt_sub_mem_of_sub_mem h𝔪 hf hφ Ψ hw
  refine ⟨x, hx, ?_⟩
  rwa [← sub_eq_zero, ← map_sub, mkQ_apply, Quotient.mk_eq_zero]

/-- **The fixed vectors span.** Let `O` be a local ring with finitely generated maximal ideal `𝔪`
and separably closed residue field of characteristic `p`, and let `φ` be an endomorphism of `O`
which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a `φ`-semilinear endomorphism of
a finite `𝔪`-adically complete `O`-module `M` whose range spans `M`, that is, whose linearization
`φ^* M → M` is surjective. Then the fixed vectors of `Ψ` span `M`. -/
theorem span_fixedPoints_eq_top_of_residue_eq_pow (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {Ψ : M →ₛₗ[φ] M}
    (hΨ : span O (Set.range Ψ) = ⊤) : span O (fixedPoints Ψ) = ⊤ := by
  have hF := Ψ.semiconj_mkQ_mapResidueField (residue_eq_iterateFrobenius hφ)
  set F := Ψ.mapResidueField (residue_eq_iterateFrobenius hφ)
  let π := (maximalIdeal O • ⊤ : Submodule O M).mkQ
  -- a set spans the reduction over `O` if and only if it spans over the residue field
  have hres (s : Set (M ⧸ (maximalIdeal O • ⊤ : Submodule O M))) :
      span (ResidueField O) s = ⊤ ↔ span O s = ⊤ := by
    rw [← restrictScalars_eq_top_iff (S := O),
      restrictScalars_span O (ResidueField O) residue_surjective]
  have hspan : span (ResidueField O) (Set.range F) = ⊤ := by
    rw [hres, eq_top_iff, ← IsLocalRing.map_mkQ_eq_top.2 hΨ, map_span, ← Set.range_comp]
    exact span_mono (Set.range_subset_iff.2 fun x ↦ ⟨π x, (hF x).symm⟩)
  rw [← IsLocalRing.map_mkQ_eq_top, map_span, image_mkQ_fixedPoints h𝔪 hf hφ, ← hres]
  exact span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius hf hspan

/-- **A basis of fixed vectors.** Under the hypotheses of
`LinearMap.span_fixedPoints_eq_top_of_residue_eq_pow`, a flat module `M` is free and has a basis of
fixed vectors of `Ψ`. This applies to the étale lattices of unit-root Frobenius modules. The
coordinates of the other fixed vectors in this basis are the elements fixed by `φ`, by
`Module.Basis.isFixedPt_iff_forall_repr`. -/
theorem exists_basis_isFixedPt_of_residue_eq_pow [Module.Flat O M] (h𝔪 : (maximalIdeal O).FG)
    (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {Ψ : M →ₛₗ[φ] M}
    (hΨ : span O (Set.range Ψ) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank O M)) O M, ∀ i, IsFixedPt Ψ (b i) := by
  exact TauCeti.IsLocalRing.exists_basis_forall_mem_of_span_eq_top
    (span_fixedPoints_eq_top_of_residue_eq_pow h𝔪 hf hφ hΨ)

end IsSepClosed

variable [IsAlgClosed (ResidueField O)] [IsAdicComplete (maximalIdeal O) M]

/-- **A fixed vector outside `𝔪 M`.** Let `O` be a local ring with finitely generated maximal ideal
`𝔪` and algebraically closed residue field of characteristic `p`, and let `φ` be an endomorphism of
`O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a `φ`-semilinear endomorphism
of a finite `𝔪`-adically complete `O`-module `M`. If some vector stays outside `𝔪 M` under every
iterate of `Ψ`, then `Ψ` has a fixed vector outside `𝔪 M`. -/
theorem exists_isFixedPt_notMem_of_iterate_notMem (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) {v : M}
    (hv : ∀ n, Ψ^[n] v ∉ (maximalIdeal O • ⊤ : Submodule O M)) :
    ∃ x, x ∉ (maximalIdeal O • ⊤ : Submodule O M) ∧ IsFixedPt Ψ x := by
  have hF := Ψ.semiconj_mkQ_mapResidueField (residue_eq_iterateFrobenius hφ)
  obtain ⟨w, hw0, hw⟩ := exists_ne_zero_isFixedPt_of_iterate_ne_zero_iterateFrobenius hf
    (Ψ.mapResidueField (residue_eq_iterateFrobenius hφ)) (v := mkQ _ v) fun n h => hv n <| by
      rwa [← hF.iterate_right n v, mkQ_apply, Quotient.mk_eq_zero] at h
  obtain ⟨x, hx, rfl⟩ := (image_mkQ_fixedPoints h𝔪 hf hφ Ψ).ge hw
  exact ⟨x, fun h ↦ hw0 (by rwa [mkQ_apply, Quotient.mk_eq_zero]), hx⟩

omit [Module.Finite O M] [IsAdicComplete (maximalIdeal O) M] in
/-- **A fixed vector in a stable submodule.** Let `O` be a local ring with finitely generated
maximal ideal `𝔪` and algebraically closed residue field of characteristic `p`, and let `φ` be an
endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `Ψ` be a
`φ`-semilinear endomorphism of an `O`-module which maps a finitely generated `𝔪`-adically complete
submodule `Λ` into itself, for instance a lattice in a vector space over the fraction field of `O`.
If some vector of `Λ` stays outside `𝔪 Λ` under every iterate of `Ψ`, then `Ψ` has a fixed vector
which lies in `Λ` and outside `𝔪 Λ`. -/
theorem exists_isFixedPt_mem_notMem_of_mapsTo (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (Ψ : M →ₛₗ[φ] M) {Λ : Submodule O M}
    [IsAdicComplete (maximalIdeal O) Λ] (hΛ : Λ.FG) (hΨ : ∀ x ∈ Λ, Ψ x ∈ Λ) {w : M} (hw : w ∈ Λ)
    (hwΛ : ∀ n, Ψ^[n] w ∉ maximalIdeal O • Λ) :
    ∃ x ∈ Λ, x ∉ maximalIdeal O • Λ ∧ IsFixedPt Ψ x := by
  have : Module.Finite O Λ := Module.Finite.iff_fg.2 hΛ
  have hsemi := semiconj_subtype_restrict hΨ
  obtain ⟨x, hx, hxΨ⟩ := exists_isFixedPt_notMem_of_iterate_notMem h𝔪 hf hφ (Ψ.restrict hΨ)
    (v := ⟨w, hw⟩) fun n h => hwΛ n <| by
      rw [mem_smul_top_iff] at h
      exact hsemi.iterate_right n ⟨w, hw⟩ ▸ h
  exact ⟨x, x.property, fun h => hx ((mem_smul_top_iff _ _ x).2 h),
    (hsemi x).symm.trans (congrArg _ hxΨ)⟩

end LinearMap
