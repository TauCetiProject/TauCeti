/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Ideal.SpanPair
import TauCeti.RingTheory.Regular.Pair

/-!
# Topological bases of adically complete modules

An **`I`-adic topological basis** (`TauCeti.AdicBasis ι I M`) of an `S`-module `M` indexed by `ι`
consists of a family of vectors `b : ι → M` whose finite `S`-linear combinations are `I`-adically
dense in `M`, together with coordinate functionals `coord : ι → M →ₗ[S] S` that read off the
coefficients of any finite combination. Every `y : M` is approximated modulo `I ^ n • M` by its
finite coordinate sums (`TauCeti.AdicBasis.eventually_sub_sum_mem`), so any submodule containing
`I ^ n • M` and every `coord i y • b i` contains `y` (`TauCeti.AdicBasis.mem_of_coord`), and if
`M` is `I`-adically separated then `coord` separates points of `M`
(`TauCeti.AdicBasis.eq_zero_of_forall_coord_eq_zero`,
`TauCeti.AdicBasis.eq_of_forall_coord_eq`). When `S` is `I`-adically separated, the coordinate
functionals are uniquely determined by `b` (`TauCeti.AdicBasis.eq_coord_of_apply_b`,
`TauCeti.AdicBasis.ext`).

To construct the coordinate functionals `coord : M →ₗ[S] S`, we first prove the adic extension
lemma `TauCeti.exists_linearMap_comp_eq_of_comap_le`: given an `I`-adically complete `S`-module
`C` and an `I`-adically dense linear map `β : F →ₗ[S] M`, any `S`-linear map `g : F →ₗ[S] C`
satisfying the `I`-adic continuity condition `∀ n, ∃ k, β⁻¹(I ^ k • M) ≤ g⁻¹(I ^ n • C)` extends
to `G : M →ₗ[S] C` with `G ∘ₗ β = g`.

When `S` is complete for a maximal ideal `I = (p, z)`, `p` is zero or regular on `M`, and `z` is
regular on `M / p M`, any set `t ⊆ M` linearly independent modulo `I M` extends to an `I`-adic
topological basis of `M` (`TauCeti.exists_adicBasis`). Consequently, if `M` is also `I`-adically
separated and has rank `< ℵ₀` over `S`, then `M` is finite and free
(`TauCeti.free_and_finite_of_isAdicComplete_of_rank_lt_aleph0`).

## Main definitions and results

* `TauCeti.exists_linearMap_comp_eq_of_comap_le`: extension of an `I`-adically continuous linear
  map into an `I`-adically complete module along an `I`-adically dense linear map (`G ∘ₗ β = g`).
* `TauCeti.AdicBasis`: structure bundling an `I`-adic topological basis indexed by `ι` and its
  coordinate forms.
* `TauCeti.AdicBasis.linearIndependent`, `TauCeti.AdicBasis.coord_b_self`,
  `TauCeti.AdicBasis.coord_b_ne`: linear independence and Kronecker-delta identities for an
  `AdicBasis`.
* `TauCeti.AdicBasis.coord_sub_mem_pow`, `TauCeti.AdicBasis.eventually_sub_sum_mem`,
  `TauCeti.AdicBasis.mem_of_coord`, `TauCeti.AdicBasis.eq_zero_of_forall_coord_eq_zero`,
  `TauCeti.AdicBasis.eq_of_forall_coord_eq`, `TauCeti.AdicBasis.eq_coord_of_apply_b`,
  `TauCeti.AdicBasis.ext`, `TauCeti.AdicBasis.toBasis`: approximation, submodule membership, point
  separation, extensionality, and conversion of a finite topological basis into a `Module.Basis`.
* `TauCeti.exists_adicBasis`: existence of an `I`-adic topological basis extending a given
  modulo-`I` linearly independent subset over a `(p, z)`-adically complete ring.
* `TauCeti.free_and_finite_of_isAdicComplete_of_rank_lt_aleph0`: a separated module of rank `< ℵ₀`
  over a `(p, z)`-adically complete ring (with `p` zero or regular on `M`, and `z` regular on
  `M / p M`) is finite and free.

## Provenance

Adapted from `New.exists_adic_extension`, `New.comap_span_pow_smul_le`, `New.Lift.AdicBasis`,
`New.Lift.exists_adicBasis`, `New.free_finite_of_rank_le`, `New.Lift.AdicBasis.coord_sub_mem_pow`,
`New.Lift.AdicBasis.eventually_sub_sum_mem`, `New.Lift.AdicBasis.mem_of_coord`, and
`New.Lift.AdicBasis.eq_zero_of_coord` in `src/Lib/General/Algebra/AdicCompletion.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1986, §8.
* M. Kisin, *Crystalline representations and `F`-crystals*, in *Algebraic Geometry and Number
  Theory*, Progr. Math. 253, Birkhäuser, 2006, §1.
-/

public section

noncomputable section

open Ideal Submodule Finsupp AdicCompletion SModEq Function Module

namespace TauCeti

/-! ### Extension of adically continuous linear maps -/

/-- **Extension of an `I`-adically continuous linear map.** Let `C` be an `I`-adically complete
`S`-module, let `β : F →ₗ[S] M` have `I`-adically dense image (surjective modulo `I • ⊤`), and
let `g : F →ₗ[S] C` satisfy `∀ n, ∃ k, comap β (I ^ k • ⊤) ≤ comap g (I ^ n • ⊤)`. Then there
exists an `S`-linear map `G : M →ₗ[S] C` with `G ∘ₗ β = g`. -/
theorem exists_linearMap_comp_eq_of_comap_le {S F M C : Type*} [CommRing S]
    [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M] [AddCommGroup C] [Module S C]
    (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M) (g : F →ₗ[S] C)
    (hdense : Surjective (mkQ (I • ⊤) ∘ₗ β))
    (hcont : ∀ n : ℕ, ∃ k : ℕ, Submodule.comap β (I ^ k • ⊤) ≤ Submodule.comap g (I ^ n • ⊤)) :
    ∃ G : M →ₗ[S] C, G ∘ₗ β = g := by
  have hsurj : Surjective (AdicCompletion.map I β) := map_surjective_of_mkQ_comp_surjective hdense
  have hker : LinearMap.ker (AdicCompletion.map I β) ≤ LinearMap.ker (AdicCompletion.map I g) := by
    refine (mk_surjective I F).forall.2 fun a ha ↦ AdicCompletion.ext fun n ↦ ?_
    obtain ⟨k, hk⟩ := hcont n
    let m : ℕ := max n k
    have hβm : β (a m) ∈ I ^ m • (⊤ : Submodule S M) :=
      (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun z : AdicCompletion I M ↦ z.val m) ha)
    have hβk : β (a m) ∈ I ^ k • (⊤ : Submodule S M) :=
      smul_mono_left (Ideal.pow_le_pow_right (le_max_right n k)) hβm
    exact calc
      g (a n) ≡ g (a m) [SMOD I ^ n • ⊤] := (a.map I g).property (le_max_left n k)
      _ ≡ 0 [SMOD I ^ n • ⊤] := SModEq.zero.2 (Submodule.mem_comap.1 (hk hβk))
  let e : (AdicCompletion I F ⧸ LinearMap.ker (AdicCompletion.map I β)) ≃ₗ[AdicCompletion I S]
      AdicCompletion I M := LinearMap.quotKerEquivOfSurjective _ hsurj
  let G : AdicCompletion I M →ₗ[AdicCompletion I S] AdicCompletion I C :=
    liftQ _ (AdicCompletion.map I g) hker ∘ₗ e.symm.toLinearMap
  refine ⟨(ofLinearEquiv I C).symm.toLinearMap ∘ₗ G.restrictScalars S ∘ₗ of I M, ?_⟩
  ext f
  simp [G, e, ← map_of, LinearEquiv.symm_apply_eq]

/-! ### `I`-adic topological bases -/

/-- A topological basis of an `S`-module `M` for the `I`-adic topology indexed by `ι` over an
`I`-adically separated ring `S`: vectors `b i` whose finite `S`-linear combinations are
`I`-adically dense in `M`, together with coordinate functionals `coord i : M →ₗ[S] S` that read off
the coefficients of any finite combination. Because `S` is `I`-adically separated, `coord` is
uniquely determined by `b` (`AdicBasis.ext`). -/
structure AdicBasis.{w, u, v} (ι : Type w) {S : Type u} [CommRing S] (I : Ideal S) [IsHausdorff I S]
    (M : Type v) [AddCommGroup M] [Module S M] where
  /-- The basis vectors in `M`. -/
  b : ι → M
  /-- The coordinate functionals on `M`. -/
  coord : ι → M →ₗ[S] S
  /-- Finite `S`-linear combinations of `b` are `I`-adically dense in `M`. -/
  dense : Surjective (mkQ (I • ⊤) ∘ₗ linearCombination S b)
  /-- Each coordinate functional `coord i` reads off the `i`-th coefficient of a finite
  combination. -/
  dual (i : ι) (f : ι →₀ S) : coord i (linearCombination S b f) = f i

attribute [simp] AdicBasis.dual

namespace AdicBasis

variable {ι S A : Type*} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S}
  [H_S : IsHausdorff I S] (c : AdicBasis ι I A)

/-- The `i`-th coordinate functional evaluates to `1` on the `i`-th basis vector. -/
@[simp]
theorem coord_b_self (i : ι) : c.coord i (c.b i) = 1 := by
  simpa using c.dual i (Finsupp.single i 1)

/-- The `i`-th coordinate functional vanishes on `c.b j` for `i ≠ j`. -/
@[simp]
theorem coord_b_ne {i j : ι} (h : i ≠ j) : c.coord i (c.b j) = 0 := by
  simpa [Finsupp.single_eq_of_ne h] using c.dual i (Finsupp.single j 1)

/-- The vectors `c.b` of an `I`-adic topological basis are linearly independent over `S`. -/
theorem linearIndependent : LinearIndependent S c.b :=
  linearIndependent_iff.2 fun f hf ↦ f.ext fun i ↦ by
    rw [← c.dual i f, hf, _root_.map_zero, Finsupp.zero_apply]

/-- If `y - ∑ f j • c.b j ∈ I ^ n • A`, then `c.coord i y - f i ∈ I ^ n` for every `i`. -/
theorem coord_sub_mem_pow {n : ℕ} {y : A} {f : ι →₀ S}
    (h : y - linearCombination S c.b f ∈ I ^ n • (⊤ : Submodule S A)) (i : ι) :
    c.coord i y - f i ∈ I ^ n := by
  have hmem := smul_top_le_comap_smul_top (I ^ n) (c.coord i) h
  simpa only [Submodule.mem_comap, map_sub, c.dual, smul_eq_mul, Ideal.mul_top] using hmem

/-- Every `y : A` is approximated modulo `I ^ n • A` by its finite coordinate sums
`∑ i ∈ F, c.coord i y • c.b i` for all sufficiently large `F : Finset ι`. -/
theorem eventually_sub_sum_mem (y : A) (n : ℕ) :
    ∀ᶠ F : Finset ι in Filter.atTop,
      y - ∑ i ∈ F, c.coord i y • c.b i ∈ I ^ n • (⊤ : Submodule S A) := by
  obtain ⟨a, ha⟩ : ∃ a : AdicCauchySequence I (ι →₀ S),
      AdicCompletion.map I (linearCombination S c.b) (AdicCompletion.mk I _ a) = of I A y :=
    (map_surjective_of_mkQ_comp_surjective c.dense).comp (mk_surjective I _) (of I A y)
  have hf : y - linearCombination S c.b (a n) ∈ I ^ n • (⊤ : Submodule S A) :=
    (Submodule.Quotient.eq _).1 (congrArg (fun z : AdicCompletion I A ↦ z.val n) ha).symm
  set f : ι →₀ S := a n
  refine Filter.mem_atTop_sets.2 ⟨f.support, fun F hF ↦ (sub_mem_iff_right _ hf).1 ?_⟩
  have hdiff : (y - linearCombination S c.b f) - (y - ∑ i ∈ F, c.coord i y • c.b i) =
      ∑ i ∈ F, (c.coord i y - f i) • c.b i := by
    simp [linearCombination_apply_of_mem_supported _ hF, sub_smul]
  rw [hdiff]
  exact sum_mem fun i _ ↦ smul_mem_smul (c.coord_sub_mem_pow hf i) mem_top

/-- A submodule `P` containing `I ^ n • A` contains `y` as soon as it contains every coordinate
term `c.coord i y • c.b i`. -/
theorem mem_of_coord {P : Submodule S A} {n : ℕ} {y : A} (hP : I ^ n • ⊤ ≤ P)
    (h : ∀ i : ι, c.coord i y • c.b i ∈ P) : y ∈ P := by
  obtain ⟨F, hF⟩ := (c.eventually_sub_sum_mem y n).exists
  exact (sub_mem_iff_left P (sum_mem fun i _ ↦ h i)).1 (hP hF)

/-- If `A` is `I`-adically separated, an element whose topological-basis coordinates all vanish
is zero. -/
theorem eq_zero_of_forall_coord_eq_zero [H : IsHausdorff I A] {y : A}
    (h : ∀ i : ι, c.coord i y = 0) : y = 0 :=
  H.haus y fun n ↦ SModEq.zero.2 (c.mem_of_coord le_rfl fun i ↦ by simp [h])

/-- If `A` is `I`-adically separated, two elements with the same topological-basis coordinates are
equal. -/
theorem eq_of_forall_coord_eq [IsHausdorff I A] {x y : A}
    (h : ∀ i : ι, c.coord i x = c.coord i y) : x = y :=
  sub_eq_zero.1 <| c.eq_zero_of_forall_coord_eq_zero fun i ↦ by rw [map_sub, h, sub_self]

/-- Any linear functional `φ : A →ₗ[S] S` agreeing with `c.coord i` on the basis vectors `c.b`
equals `c.coord i`. -/
theorem eq_coord_of_apply_b (i : ι) (φ : A →ₗ[S] S)
    (hφ : ∀ j : ι, φ (c.b j) = c.coord i (c.b j)) : φ = c.coord i := by
  ext y
  refine sub_eq_zero.1 (H_S.haus _ fun n ↦ SModEq.zero.2 ?_)
  obtain ⟨F, hF⟩ := (c.eventually_sub_sum_mem y n).exists
  have hsub : (φ - c.coord i) (y - ∑ j ∈ F, c.coord j y • c.b j) ∈
      I ^ n • (⊤ : Submodule S S) :=
    smul_top_le_comap_smul_top (I ^ n) (φ - c.coord i) hF
  have hzero : (φ - c.coord i) (∑ j ∈ F, c.coord j y • c.b j) = 0 := by
    simp [map_sum, map_smul, hφ]
  simpa only [map_sub, hzero, sub_zero, LinearMap.sub_apply, smul_eq_mul, Ideal.mul_top] using hsub

/-- Two `I`-adic topological bases with the same basis vectors are equal. -/
@[ext]
theorem ext {c₁ c₂ : AdicBasis ι I A} (h : ∀ i : ι, c₁.b i = c₂.b i) :
    c₁ = c₂ := by
  have hb : c₁.b = c₂.b := funext h
  have hcoord : c₁.coord = c₂.coord := funext fun i ↦
    c₂.eq_coord_of_apply_b i (c₁.coord i) fun j ↦ by
      by_cases hij : i = j
      · subst hij; rw [c₂.coord_b_self, ← h i, c₁.coord_b_self]
      · rw [c₂.coord_b_ne hij, ← h j, c₁.coord_b_ne hij]
  cases c₁
  cases c₂
  simp only [mk.injEq]
  exact ⟨hb, hcoord⟩

end AdicBasis

namespace AdicBasis

variable {ι S A : Type*} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S}
  [IsAdicComplete I S]

/-- A finite `I`-adic topological basis of an `I`-adically separated module over an `I`-adically
complete ring is an actual `Module.Basis`, with basis vectors `c.b` and coordinates `c.coord`. -/
def toBasis [Finite ι] [IsHausdorff I A] (c : AdicBasis ι I A) : Module.Basis ι S A :=
  have : IsPrecomplete I (ι →₀ S) := IsPrecomplete.of_finite I (ι →₀ S)
  Module.Basis.mk c.linearIndependent <| by
    rw [← Finsupp.range_linearCombination,
      LinearMap.range_eq_top.2 (surjective_of_mkQ_comp_surjective c.dense)]

/-- The `i`-th basis vector of `c.toBasis` is `c.b i`. -/
@[simp]
theorem toBasis_apply [Finite ι] [IsHausdorff I A] (c : AdicBasis ι I A) (i : ι) :
    c.toBasis i = c.b i := by
  simp [toBasis]

/-- The `i`-th coordinate of `x` with respect to `c.toBasis` is `c.coord i x`. -/
@[simp]
theorem toBasis_repr_apply [Finite ι] [IsHausdorff I A] (c : AdicBasis ι I A) (x : A) (i : ι) :
    c.toBasis.repr x i = c.coord i x := by
  have hb : (c.toBasis : ι → A) = c.b := funext c.toBasis_apply
  have hx : linearCombination S c.b (c.toBasis.repr x) = x := by
    simpa only [hb] using c.toBasis.linearCombination_repr x
  exact (c.dual i (c.toBasis.repr x)).symm.trans (congrArg (c.coord i) hx)

end AdicBasis

/-! ### Existence of `(p, z)`-adic topological bases and finite freeness -/

/-- **Existence of an `I`-adic topological basis.** Let `S` be complete for a maximal ideal
`I = (p, z)`, and let `M` be an `S`-module on which `p` is zero or regular (`hp`) and `z` is
regular on `M / p M` (`hz`). Then every set `t ⊆ M` whose images in `M / I M` are linearly
independent over `S ⧸ I` is contained in the range of an `I`-adic topological basis of `M`. -/
theorem exists_adicBasis {S : Type*} {M : Type v} [CommRing S] [AddCommGroup M] [Module S M]
    {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal] [IsAdicComplete I S]
    (hp : p = 0 ∨ IsSMulRegular M p) (hz : IsSMulRegular (QuotSMulTop p M) z)
    (t : Set M) (ht : LinearIndepOn (S ⧸ I) (I • ⊤ : Submodule S M).mkQ t) :
    ∃ (ι : Type v) (c : AdicBasis ι I M), t ⊆ Set.range c.b := by
  let : Field (S ⧸ I) := Ideal.Quotient.field I
  obtain ⟨s, -, hts, hspan, hindep⟩ := exists_linearIndepOn_extension ht le_top
  let β : (s →₀ S) →ₗ[S] M := linearCombination S (Subtype.val : s → M)
  have hdense : Surjective (mkQ (I • ⊤) ∘ₗ β) := fun q ↦ by
    obtain ⟨y, rfl⟩ := mkQ_surjective _ q
    have hmem : mkQ (I • ⊤) y ∈ span S ((I • ⊤ : Submodule S M).mkQ '' s) :=
      (restrictScalars_span S _ Ideal.Quotient.mk_surjective _).le
        (hspan (Set.mem_image_of_mem _ (Set.mem_univ y)))
    simpa [mem_span_iff_linearCombination, β] using hmem
  have hcoef₁ : comap β (span {p, z} • ⊤) ≤ span {p, z} • ⊤ := by
    rw [← hI]
    intro x hx
    have hcoef : ∀ i : s, Ideal.Quotient.mk I (x i) = 0 :=
      linearIndependent_iff''.1 hindep x.support (fun i ↦ Ideal.Quotient.mk I (x i))
        (fun i hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])
        ((map_sum (mkQ _) _ _).symm.trans (SModEq.zero.2 hx))
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← mul_one (x i), ← smul_eq_mul, ← Finsupp.smul_single]
    exact smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp (hcoef i)) mem_top
  have hcoef₂ (n : ℕ) : comap β (span {z ^ n, p} • ⊤) ≤ span {z ^ n, p} • ⊤ :=
    comap_span_pow_pair_smul_top_le β z hcoef₁ (.inr hz) n
  have hcoef₃ (n : ℕ) : comap β (span {p ^ n, z ^ n} • ⊤) ≤ span {p ^ n, z ^ n} • ⊤ :=
    comap_span_pow_pair_smul_top_le β p (hcoef₂ n)
      (eq_zero_or_isSMulRegular_quotSMulTop_pow hp hz n) n
  have hcont (i : s) (n : ℕ) : ∃ k : ℕ,
      comap β (I ^ k • ⊤) ≤ Submodule.comap (lapply i) (I ^ n • (⊤ : Submodule S S)) :=
    ⟨n + n, fun _ hf ↦ smul_top_le_comap_smul_top _ _ <|
      smul_mono_left (hI ▸ span_pow_pair_le_span_pair_pow p z n) <|
        hcoef₃ n <| smul_mono_left (hI ▸ span_pair_pow_add_le_span_pow_pair p z n n) hf⟩
  choose coord hcoord using fun i : s ↦
    exists_linearMap_comp_eq_of_comap_le I β (lapply i) hdense (hcont i)
  exact ⟨s, ⟨Subtype.val, coord, hdense, fun i ↦ LinearMap.congr_fun (hcoord i)⟩, by simpa⟩

/-- **Finite freeness from a rank bound `< ℵ₀`.** Let `S` be complete for a maximal ideal
`I = (p, z)`, and let `M` be an `I`-adically separated `S`-module of rank `< ℵ₀`. Suppose that
`p` is zero or regular on `M` (`hp`), and that `z` is regular on `M / p M` (`hz`). Then `M` is
free and finitely generated over `S`. -/
theorem free_and_finite_of_isAdicComplete_of_rank_lt_aleph0 {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z})
    [hmax : I.IsMaximal] [IsAdicComplete I S] [IsHausdorff I M]
    (hp : p = 0 ∨ IsSMulRegular M p) (hz : IsSMulRegular (QuotSMulTop p M) z)
    (hrank : Module.rank S M < Cardinal.aleph0) :
    Module.Free S M ∧ Module.Finite S M := by
  have : Nontrivial S := nontrivial_of_ne 0 1 fun h01 ↦
    hmax.ne_top (Ideal.eq_top_of_isUnit_mem I (h01 ▸ I.zero_mem) isUnit_one)
  obtain ⟨ι, c, -⟩ := exists_adicBasis hI hp hz ∅ (by simp)
  have : Finite ι :=
    Cardinal.mk_lt_aleph0_iff.1 (c.linearIndependent.cardinal_le_rank.trans_lt hrank)
  exact ⟨Module.Free.of_basis c.toBasis, Module.Finite.of_basis c.toBasis⟩

end TauCeti

end
