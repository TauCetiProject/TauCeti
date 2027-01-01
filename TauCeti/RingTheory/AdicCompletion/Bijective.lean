/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Exactness

/-!
# Maps that are bijective on adic completions

Let `I` be an ideal of a commutative ring `R`. An `R`-linear map `f : M →ₗ[R] N` induces a
bijection `AdicCompletion.map I f` of `I`-adic completions exactly when it is onto modulo `I` and
`f x ∈ Iⁿ N` forces `x ∈ Iⁿ M` for every `n` (`AdicCompletion.map_bijective_iff`). For `I = (p)`
these are the conditions that `f` be onto modulo `p` and that `pⁿ ∣ f x` imply `pⁿ ∣ x`. Both
conditions are tested on `M` and `N` themselves, without completing.

Maps that are bijective on completions are invisible to complete targets: along such an `f`,
every linear map to an `I`-adically complete module extends uniquely
(`AdicCompletion.bijective_comp_of_map_bijective`), and along such an algebra map, every algebra
map to an `I`-adically complete algebra extends uniquely
(`AdicCompletion.bijective_algHom_comp_of_map_bijective`). Uniqueness needs only surjectivity on
completions and a Hausdorff target (`AdicCompletion.injective_comp_of_map_surjective`,
`AdicCompletion.injective_algHom_comp_of_map_surjective`). The extension of an algebra map is the
extension of its underlying linear map, which is multiplicative by uniqueness of linear extensions,
applied once in each variable. For `I` finitely generated, the canonical map `M → AdicCompletion I
M` is bijective on completions (`AdicCompletion.bijective_map_of`).

When every reduction `N ⧸ Iⁿ N` is projective over `R ⧸ Iⁿ`, the second condition only needs
to be checked for `n = 1` (`AdicCompletion.map_bijective_of_projective`): a section of the
reduction of `f` modulo `Iⁿ` splits off its kernel `K`, and injectivity modulo `I` gives
`K = I • K`, which vanishes because `Iⁿ` kills `K`. This is the lifted-basis property of
orthonormalizable modules.

This is the form in which `p`-adic completions are compared with each other: a map of
`p`-torsion-free algebras that is an isomorphism modulo `p`, or the inclusion of an algebra into
its completion, does not change the maps into `p`-adically complete algebras.

Algebra maps into a complete algebra also extend along dense fractions. Let `V` be a domain over `R`
in which every element is approximated `ϖ`-adically by fractions `a / b` with `a, b ∈ R`, such as
the completion of a valuation ring of the fraction field of a quotient of `R`. An `R`-algebra map
from `V` to a `ϖ`-adically complete `R`-algebra `T` exists if the divisibility relations `b ∣ a`
with `b ≠ 0` that hold in `V` hold in `T`, and the elements of `R` not vanishing in `V` are
nonzerodivisors in `T` (`IsAdicComplete.nonempty_algHom_of_dense_fractions`).

## Main results

* `AdicCompletion.map_bijective_iff`: `map I f` is bijective if and only if `f` is onto modulo `I`
  and `f⁻¹ (Iⁿ N) ≤ Iⁿ M` for every `n`.
* `AdicCompletion.injective_comp_of_map_surjective`,
  `AdicCompletion.injective_algHom_comp_of_map_surjective`: if `map I f` is surjective, then
  linear (or algebra) maps into an `I`-adically Hausdorff target are determined by their composite
  with `f`.
* `AdicCompletion.bijective_comp_of_map_bijective`: if `map I f` is bijective, then
  `g ↦ g ∘ₗ f` is a bijection from linear maps `N →ₗ[R] P` to linear maps `M →ₗ[R] P`, for every
  `I`-adically complete `P`.
* `AdicCompletion.bijective_algHom_comp_of_map_bijective`: the same for algebra maps along an
  algebra map `κ : A →ₐ[R] B`, into an `I`-adically complete `R`-algebra.
* `AdicCompletion.comap_pow_smul_top_le_of_projective`,
  `AdicCompletion.map_bijective_of_projective`: if `f` is bijective modulo `I` and the reductions
  `N ⧸ Iⁿ N` are projective over `R ⧸ Iⁿ`, then `f x ∈ Iⁿ N` forces `x ∈ Iⁿ M`, and `map I f` is
  bijective.
* `AdicCompletion.bijective_map_of`: for `I` finitely generated, `M → AdicCompletion I M` induces a
  bijection of completions.
* `IsAdicComplete.nonempty_algHom_of_dense_fractions`: existence of algebra maps out of a domain in
  which fractions are dense.

## References

* [Stacks Project, Tag 0317](https://stacks.math.columbia.edu/tag/0317) (the completion of a
  module and its universal property).
-/

public section

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}

/-- If `map I f` is onto, then every element of `Iⁿ N` is the image under `map I f` of an element
of `Iⁿ` times the completion of `M`, up to the canonical map `N → AdicCompletion I N`. -/
private theorem exists_mem_pow_smul_top_map_eq_of (hf : Function.Surjective (map I f)) {n : ℕ}
    {y : N} (hy : y ∈ (I ^ n • ⊤ : Submodule R N)) :
    ∃ w ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I M)), map I f w = of I N y := by
  induction hy using Submodule.smul_induction_on' with
  | smul a ha y _ =>
    obtain ⟨z, hz⟩ := hf (of I N y)
    exact ⟨a • z, Submodule.smul_mem_smul ha Submodule.mem_top, by
      rw [LinearMap.map_smul_of_tower, hz, map_smul]⟩
  | add y₁ _ y₂ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁, h₁⟩ := ih₁
    obtain ⟨w₂, hw₂, h₂⟩ := ih₂
    exact ⟨w₁ + w₂, add_mem hw₁ hw₂, by rw [map_add, map_add, h₁, h₂]⟩

/-- **Bijectivity on completions, tested before completing.** The map of `I`-adic completions
induced by `f : M →ₗ[R] N` is bijective if and only if `f` is onto modulo `I` and `f x ∈ Iⁿ N`
implies `x ∈ Iⁿ M` for every `n`. For `I = (p)`: `f` is onto modulo `p`, and `pⁿ ∣ f x` implies
`pⁿ ∣ x`. -/
theorem map_bijective_iff :
    Function.Bijective (map I f) ↔ Function.Surjective ((I • ⊤ : Submodule R N).mkQ ∘ₗ f) ∧
      ∀ n, (I ^ n • ⊤ : Submodule R N).comap f ≤ I ^ n • ⊤ := by
  refine ⟨fun hf ↦ ⟨fun y ↦ ?_, fun n x hx ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨map_injective_of_comap_pow_smul_top_le (k := 0) h₂, map_surjective_of_mkQ_comp_surjective h₁⟩⟩
  · -- Compare the first coordinates of `of y` and of a preimage under `map I f`.
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨z, hz⟩ := hf.2 (of I N y)
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z.val 1)
    refine ⟨x, ?_⟩
    have h := congrArg (fun w ↦ w.val 1) hz
    simp only [map_val_apply, ← hx, LinearMap.reduceModIdeal_apply, of_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq, pow_one] at h
    simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] using h
  · -- `of x` lies in `Iⁿ` times the completion, so its `n`-th coordinate vanishes.
    obtain ⟨w, hw, hwx⟩ := exists_mem_pow_smul_top_map_eq_of hf.2 hx
    rw [← map_of] at hwx
    obtain rfl := hf.1 hwx
    exact of_mem_pow_smul_top_iff.mp hw

/-- **Linear maps into a separated module are determined along a map surjective on
completions.** If `f : M →ₗ[R] N` induces a surjection of `I`-adic completions and `P` is
`I`-adically Hausdorff, then `g ↦ g ∘ₗ f` is injective on linear maps `N →ₗ[R] P`. -/
theorem injective_comp_of_map_surjective (hf : Function.Surjective (map I f)) [IsHausdorff I P] :
    Function.Injective fun g : N →ₗ[R] P ↦ g ∘ₗ f := by
  intro g g' h
  -- `map I g` and `map I g'` agree after the surjection `map I f`, and `P` is Hausdorff.
  have hmap : map I g = map I g' := LinearMap.ext fun z ↦ by
    obtain ⟨w, rfl⟩ := hf z
    rw [← LinearMap.comp_apply, map_comp, ← LinearMap.comp_apply (map I g'), map_comp]
    exact congr($(congrArg (map I) h) w)
  exact LinearMap.ext fun y ↦ of_injective I P (by rw [← map_of, hmap, map_of])

/-- **Linear maps into a complete module extend uniquely along a map bijective on completions.**
If `f : M →ₗ[R] N` induces a bijection of `I`-adic completions and `P` is `I`-adically complete,
then `g ↦ g ∘ₗ f` is a bijection from linear maps `N →ₗ[R] P` to linear maps `M →ₗ[R] P`. -/
theorem bijective_comp_of_map_bijective (hf : Function.Bijective (map I f)) [IsAdicComplete I P] :
    Function.Bijective fun g : N →ₗ[R] P ↦ g ∘ₗ f := by
  refine ⟨injective_comp_of_map_surjective hf.2, fun h ↦ ?_⟩
  -- Complete, invert `map I f`, apply `map I h`, and return to `P`.
  let e := (LinearEquiv.ofBijective (map I f) hf).restrictScalars R
  refine ⟨(ofLinearEquiv I P).symm.toLinearMap ∘ₗ (map I h).restrictScalars R ∘ₗ
    e.symm.toLinearMap ∘ₗ of I N, LinearMap.ext fun x ↦ ?_⟩
  have hx : e.symm (of I N (f x)) = of I M x :=
    e.symm_apply_eq.mpr (map_of I f x).symm
  simp [hx, map_of]

/-- **Algebra maps into a separated algebra are determined along a map surjective on
completions.** Let `κ : A →ₐ[R] B` be an algebra map whose underlying linear map induces a
surjection of `I`-adic completions, and let `C` be an `I`-adically Hausdorff `R`-algebra. Then
`g ↦ g.comp κ` is injective on algebra maps `B →ₐ[R] C`. -/
theorem injective_algHom_comp_of_map_surjective {A B C : Type*} [Ring A] [Ring B] [Ring C]
    [Algebra R A] [Algebra R B] [Algebra R C] {κ : A →ₐ[R] B}
    (hκ : Function.Surjective (map I κ.toLinearMap)) [IsHausdorff I C] :
    Function.Injective fun g : B →ₐ[R] C ↦ g.comp κ := fun g g' h ↦
  AlgHom.toLinearMap_injective <| injective_comp_of_map_surjective (P := C) hκ <| by
    simpa only [AlgHom.comp_toLinearMap] using congrArg AlgHom.toLinearMap h

/-- **Algebra maps into a complete algebra extend uniquely along a map bijective on
completions.** Let `κ : A →ₐ[R] B` be an algebra map whose underlying linear map induces a
bijection of `I`-adic completions, and let `C` be an `I`-adically complete `R`-algebra. Then
`g ↦ g.comp κ` is a bijection from algebra maps `B →ₐ[R] C` to algebra maps `A →ₐ[R] C`. -/
theorem bijective_algHom_comp_of_map_bijective {A B C : Type*} [Ring A] [Ring B] [Ring C]
    [Algebra R A] [Algebra R B] [Algebra R C] {κ : A →ₐ[R] B}
    (hκ : Function.Bijective (map I κ.toLinearMap)) [IsAdicComplete I C] :
    Function.Bijective fun g : B →ₐ[R] C ↦ g.comp κ := by
  have hlin := bijective_comp_of_map_bijective (P := C) hκ
  refine ⟨injective_algHom_comp_of_map_surjective hκ.2, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := hlin.2 h.toLinearMap
  have hgκ (a : A) : g (κ a) = h a := congr($hg a)
  -- The linear extension `g` is multiplicative: both sides of `g (x * y) = g x * g y` are linear
  -- in `y`, and agree on the image of `κ`; first for `x` in the image of `κ`, then for all `x`.
  have hmul₁ (a : A) (y : B) : g (y * κ a) = g y * h a := by
    have : g ∘ₗ LinearMap.mulRight R (κ a) = LinearMap.mulRight R (h a) ∘ₗ g :=
      hlin.1 <| LinearMap.ext fun b ↦ by simp [← map_mul, hgκ]
    exact congr($this y)
  have hmul (x y : B) : g (x * y) = g x * g y := by
    have : g ∘ₗ LinearMap.mulLeft R x = LinearMap.mulLeft R (g x) ∘ₗ g :=
      hlin.1 <| LinearMap.ext fun a ↦ by simp [hmul₁, hgκ]
    exact congr($this y)
  exact ⟨AlgHom.ofLinearMap g (by rw [← map_one κ, hgκ, map_one]) hmul,
    AlgHom.ext fun a ↦ hgκ a⟩

/-- **A module and its completion have the same completion.** For a finitely generated ideal `I`,
the canonical map `M → AdicCompletion I M` induces a bijection of `I`-adic completions. Hence, by
`AdicCompletion.bijective_comp_of_map_bijective`, linear maps from `M` to `I`-adically complete
modules extend uniquely to its completion. -/
theorem bijective_map_of (hI : I.FG) : Function.Bijective (map I (of I M)) := by
  refine map_bijective_iff.mpr ⟨?_, fun n x hx ↦ ?_⟩
  · rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]
    exact range_of_sup_smul_top_eq_top hI M
  · exact of_mem_pow_smul_top_iff.mp hx

/-- If `f` is onto modulo `I`, then it is onto modulo every power of `I`. -/
theorem reduceModIdeal_surjective_of_mkQ_comp_surjective
    (hf : Function.Surjective ((I • ⊤ : Submodule R N).mkQ ∘ₗ f)) (n : ℕ) :
    Function.Surjective (f.reduceModIdeal (I ^ n)) := by
  intro y
  obtain ⟨z, rfl⟩ := eval_surjective I N n y
  obtain ⟨x, rfl⟩ := map_surjective_of_mkQ_comp_surjective hf z
  exact ⟨x.val n, (map_val_apply I f x).symm⟩

/-- **Injectivity modulo `I` propagates through projective reductions.** Let `f` be onto modulo
`I`, let `f x ∈ I N` force `x ∈ I M`, and let `N ⧸ Iⁿ N` be projective over `R ⧸ Iⁿ`. Then
`f x ∈ Iⁿ N` forces `x ∈ Iⁿ M`. -/
theorem comap_pow_smul_top_le_of_projective (n : ℕ)
    [Module.Projective (R ⧸ I ^ n) (N ⧸ (I ^ n • ⊤ : Submodule R N))]
    (hsurj : Function.Surjective ((I • ⊤ : Submodule R N).mkQ ∘ₗ f))
    (hinj : (I • ⊤ : Submodule R N).comap f ≤ I • ⊤) :
    (I ^ n • ⊤ : Submodule R N).comap f ≤ I ^ n • ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set g := f.reduceModIdeal (I ^ n)
  -- Split the surjection `g` by a section `s`; then `π = 1 - s ∘ g` projects onto `ker g`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id
    (reduceModIdeal_surjective_of_mkQ_comp_surjective hsurj n)
  let π := (LinearMap.id - s ∘ₗ g).restrictScalars R
  have hπ (x : M ⧸ (I ^ n • ⊤ : Submodule R M)) (hx : g x = 0) : π x = x := by
    simp [π, hx]
  have hπg (x : M ⧸ (I ^ n • ⊤ : Submodule R M)) : g (π x) = 0 := by
    simp [π, ← LinearMap.comp_apply g s, hs]
  let K := (LinearMap.ker g).restrictScalars R
  have hK (y : M) : Submodule.Quotient.mk y ∈ K ↔ f y ∈ (I ^ n • ⊤ : Submodule R N) := by
    simp [K, g, Submodule.Quotient.mk_eq_zero]
  -- Injectivity modulo `I` puts `K` inside `I • ⊤`, and applying `π` gives `K ≤ I • K`.
  have hKI : K ≤ I • K := by
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hy : f y ∈ (I • ⊤ : Submodule R N) :=
      Submodule.smul_mono_left (Ideal.pow_le_self hn.ne') ((hK y).mp hx)
    have hmem : Submodule.Quotient.mk y ∈
        (I • ⊤ : Submodule R (M ⧸ (I ^ n • ⊤ : Submodule R M))) := by
      rw [← Submodule.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem (hinj hy)
    have hle : (I • ⊤ : Submodule R _).map π ≤ I • K := by
      rw [Submodule.map_smul'']
      refine smul_mono_right _ ?_
      rintro _ ⟨z, -, rfl⟩
      exact hπg z
    rw [← hπ _ hx]
    exact hle (Submodule.mem_map_of_mem hmem)
  -- Since `Iⁿ` kills `M ⧸ Iⁿ M`, the submodule `K ≤ Iⁿ • K` is zero.
  have h0 : I ^ n • (⊤ : Submodule R (M ⧸ (I ^ n • ⊤ : Submodule R M))) = ⊥ := by
    rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
    exact (Module.isTorsionBySet_iff_subset_annihilator _ _).mp
      (Module.isTorsionBySet_quotient_ideal_smul M (I ^ n))
  intro x hx
  have := (le_pow_smul hKI n).trans (smul_mono_right _ le_top) ((hK x).mpr hx)
  rwa [h0, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at this

/-- **Bijectivity on completions from bijectivity modulo `I`.** If every reduction `N ⧸ Iⁿ N` is
projective over `R ⧸ Iⁿ`, then `map I f` is bijective as soon as `f` is onto modulo `I` and
`f x ∈ I N` forces `x ∈ I M`. -/
theorem map_bijective_of_projective
    [∀ n, Module.Projective (R ⧸ I ^ n) (N ⧸ (I ^ n • ⊤ : Submodule R N))]
    (hsurj : Function.Surjective ((I • ⊤ : Submodule R N).mkQ ∘ₗ f))
    (hinj : (I • ⊤ : Submodule R N).comap f ≤ I • ⊤) :
    Function.Bijective (map I f) :=
  map_bijective_iff.mpr ⟨hsurj, fun n ↦ comap_pow_smul_top_le_of_projective n hsurj hinj⟩

end AdicCompletion

section DenseFractions

open scoped nonZeroDivisors

variable {R V T : Type*} [CommRing R] [CommRing V] [IsDomain V] [Algebra R V] [CommRing T]
  [Algebra R T]

variable (R V T) in
/-- The pairs `(z, t) ∈ V × T` which are approximated `ϖ`-adically by common fractions `a / b` of
elements of `R`. This is the graph of the map of
`IsAdicComplete.nonempty_algHom_of_dense_fractions`. -/
private def fractionGraph (ϖ : R) : Subalgebra R (V × T) where
  carrier := {x | ∀ n : ℕ, ∃ a b : R, algebraMap R V b ≠ 0 ∧
    algebraMap R V (ϖ ^ n * b) ∣ x.1 * algebraMap R V b - algebraMap R V a ∧
      algebraMap R T (ϖ ^ n * b) ∣ x.2 * algebraMap R T b - algebraMap R T a}
  mul_mem' := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ hx hx' n
    obtain ⟨a, b, hb, ⟨c, hc⟩, d, hd⟩ := hx n
    obtain ⟨a', b', hb', ⟨c', hc'⟩, d', hd'⟩ := hx' n
    simp only [map_mul, map_pow] at hc hd hc' hd'
    refine ⟨a * a', b * b', by simpa using ⟨hb, hb'⟩,
      ⟨z * c' + (z' - algebraMap R V ϖ ^ n * c') * c, ?_⟩,
      ⟨t * d' + (t' - algebraMap R T ϖ ^ n * d') * d, ?_⟩⟩ <;>
      simp only [Prod.mk_mul_mk, map_mul, map_pow]
    · linear_combination z * algebraMap R V b * hc' + algebraMap R V a' * hc -
        algebraMap R V ϖ ^ n * algebraMap R V b * c * hc'
    · linear_combination t * algebraMap R T b * hd' + algebraMap R T a' * hd -
        algebraMap R T ϖ ^ n * algebraMap R T b * d * hd'
  add_mem' := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ hx hx' n
    obtain ⟨a, b, hb, ⟨c, hc⟩, d, hd⟩ := hx n
    obtain ⟨a', b', hb', ⟨c', hc'⟩, d', hd'⟩ := hx' n
    simp only [map_mul, map_pow] at hc hd hc' hd'
    refine ⟨a * b' + a' * b, b * b', by simpa using ⟨hb, hb'⟩, ⟨c + c', ?_⟩, ⟨d + d', ?_⟩⟩ <;>
      simp only [Prod.mk_add_mk, map_add, map_mul, map_pow]
    · linear_combination algebraMap R V b' * hc + algebraMap R V b * hc'
    · linear_combination algebraMap R T b' * hd + algebraMap R T b * hd'
  algebraMap_mem' r n := ⟨r, 1, by simp, by simp, by simp⟩

/-- `fractionGraph` is the graph of a partial map: its elements over `0 ∈ V` vanish. -/
private theorem snd_eq_zero_of_mem_fractionGraph {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) T]
    (hϖ : algebraMap R V ϖ ≠ 0) (hreg : ∀ b : R, algebraMap R V b ≠ 0 → algebraMap R T b ∈ T⁰)
    (hdvd : ∀ a b : R, algebraMap R V b ≠ 0 → algebraMap R V b ∣ algebraMap R V a →
      algebraMap R T b ∣ algebraMap R T a)
    {x : V × T} (hx : x ∈ fractionGraph R V T ϖ) (h0 : x.1 = 0) : x.2 = 0 := by
  have : IsHausdorff (Ideal.span {algebraMap R T ϖ}) T := (IsHausdorff.span_algebraMap_iff ϖ).2 ‹_›
  refine IsHausdorff.eq_zero_of_forall_pow_dvd (algebraMap R T ϖ) fun n ↦ ?_
  obtain ⟨a, b, hb, hc, d, hd⟩ := hx n
  rw [h0, zero_mul, zero_sub, dvd_neg] at hc
  obtain ⟨e, he⟩ := hdvd _ _ (by simpa [hb] using fun h ↦ (hϖ h).elim) hc
  rw [map_mul, map_pow] at hd he
  exact ⟨d + e, (mul_cancel_right_mem_nonZeroDivisors (hreg b hb)).1
    (by linear_combination hd + he)⟩

/-- If fractions are dense in `V` and `T` is complete, `fractionGraph` is defined on all of `V`. -/
private theorem exists_mem_fractionGraph {ϖ : R} [IsPrecomplete (Ideal.span {ϖ}) T]
    (hϖ : algebraMap R V ϖ ≠ 0) (hreg : ∀ b : R, algebraMap R V b ≠ 0 → algebraMap R T b ∈ T⁰)
    (hdvd : ∀ a b : R, algebraMap R V b ≠ 0 → algebraMap R V b ∣ algebraMap R V a →
      algebraMap R T b ∣ algebraMap R T a)
    (hdense : ∀ (z : V) (n : ℕ), ∃ a b : R, algebraMap R V b ≠ 0 ∧
      algebraMap R V (ϖ ^ n * b) ∣ z * algebraMap R V b - algebraMap R V a) (z : V) :
    ∃ t : T, (z, t) ∈ fractionGraph R V T ϖ := by
  choose a b hb c hc using hdense z
  simp only [map_mul, map_pow] at hc
  have hb' (n : ℕ) : algebraMap R T (b n) ∣ algebraMap R T (a n) :=
    hdvd _ _ (hb n) ⟨z - algebraMap R V ϖ ^ n * c n, by linear_combination -hc n⟩
  choose t ht using hb'
  -- the values `t n` of the fractions `a n / b n` form a Cauchy sequence
  have hcauchy (n : ℕ) : algebraMap R T ϖ ^ n ∣ t (n + 1) - t n := by
    have hbb : algebraMap R V (b (n + 1) * b n) ≠ 0 := by simpa using ⟨hb (n + 1), hb n⟩
    obtain ⟨d, hd⟩ := hdvd (a (n + 1) * b n - a n * b (n + 1)) (ϖ ^ n * (b (n + 1) * b n))
      (by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero n hϖ) hbb)
      ⟨c n - algebraMap R V ϖ * c (n + 1), by
        simp only [map_mul, map_pow, map_sub]
        linear_combination algebraMap R V (b (n + 1)) * hc n - algebraMap R V (b n) * hc (n + 1)⟩
    refine ⟨d, (mul_cancel_right_mem_nonZeroDivisors (hreg _ hbb)).1 ?_⟩
    simp only [map_mul, map_pow, map_sub, ht] at hd ⊢
    linear_combination hd
  have hmem {n : ℕ} {y : T} :
      y ∈ (Ideal.span {ϖ} ^ n • ⊤ : Submodule R T) ↔ algebraMap R T ϖ ^ n ∣ y := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp [dvd_iff_exists_eq_mul_right, Algebra.smul_def, eq_comm]
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem fun n ↦
    hmem.2 (hcauchy n)
  refine ⟨L, fun n ↦ ⟨a n, b n, hb n, ⟨c n, by simpa using hc n⟩, ?_⟩⟩
  obtain ⟨d, hd⟩ := hmem.1 (hL n)
  exact ⟨-d, by rw [map_mul, map_pow, ht]; linear_combination -algebraMap R T (b n) * hd⟩

/-- **Algebra maps into a complete algebra extend along dense fractions.** Let `V` be a domain over
`R` in which every element is a `ϖ`-adic limit of fractions `a / b`, in the sense that
`ϖ ^ n b ∣ z b - a` for suitable `a, b ∈ R` with `b ≠ 0` in `V`. Let `T` be a `ϖ`-adically complete
`R`-algebra in which the elements of `R` not vanishing in `V` are nonzerodivisors, and in which
`b ∣ a` whenever `b ∣ a` holds in `V` with `b ≠ 0`. Then there is an `R`-algebra map `V → T`. -/
theorem IsAdicComplete.nonempty_algHom_of_dense_fractions {ϖ : R}
    [IsAdicComplete (Ideal.span {ϖ}) T] (hϖ : algebraMap R V ϖ ≠ 0)
    (hreg : ∀ b : R, algebraMap R V b ≠ 0 → algebraMap R T b ∈ T⁰)
    (hdvd : ∀ a b : R, algebraMap R V b ≠ 0 → algebraMap R V b ∣ algebraMap R V a →
      algebraMap R T b ∣ algebraMap R T a)
    (hdense : ∀ (z : V) (n : ℕ), ∃ a b : R, algebraMap R V b ≠ 0 ∧
      algebraMap R V (ϖ ^ n * b) ∣ z * algebraMap R V b - algebraMap R V a) :
    Nonempty (V →ₐ[R] T) := by
  let G := fractionGraph R V T ϖ
  have hbij : Function.Bijective ((AlgHom.fst R V T).comp G.val) :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (Prod.ext hx
      (snd_eq_zero_of_mem_fractionGraph hϖ hreg hdvd x.property hx)),
      fun z ↦ (exists_mem_fractionGraph hϖ hreg hdvd hdense z).elim fun t ht ↦
        ⟨⟨(z, t), ht⟩, rfl⟩⟩
  exact ⟨((AlgHom.snd R V T).comp G.val).comp (AlgEquiv.ofBijective _ hbij).symm⟩

end DenseFractions
