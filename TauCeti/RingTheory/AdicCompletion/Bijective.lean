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
  refine map_bijective_iff.mpr ⟨fun z ↦ ?_, fun n x hx ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z.val 1)
    refine ⟨x, ?_⟩
    have hmem : of I M x - z ∈ (I ^ 1 • ⊤ : Submodule R (AdicCompletion I M)) := by
      rw [pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, eval_of, eval_apply, ← hx,
        Submodule.mkQ_apply, sub_self]
    rw [pow_one] at hmem
    simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] using hmem
  · exact of_mem_pow_smul_top_iff.mp hx

/-- If `f` is onto modulo `I`, then it is onto modulo every power of `I`. -/
theorem surjective_reduceModIdeal_pow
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
    (surjective_reduceModIdeal_pow hsurj n)
  let π := (LinearMap.id - s ∘ₗ g).restrictScalars R
  have hπ (x : M ⧸ (I ^ n • ⊤ : Submodule R M)) (hx : g x = 0) : π x = x := by
    simp [π, hx]
  have hπg (x : M ⧸ (I ^ n • ⊤ : Submodule R M)) : g (π x) = 0 := by
    simp [π, ← LinearMap.comp_apply g s, hs]
  let K := (LinearMap.ker g).restrictScalars R
  -- Injectivity modulo `I` puts `K` inside `I • ⊤`, and applying `π` gives `K ≤ I • K`.
  have hKI : K ≤ I • K := by
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hy : f y ∈ (I • ⊤ : Submodule R N) := by
      have : f y ∈ (I ^ n • ⊤ : Submodule R N) := by
        simpa [K, g, Submodule.Quotient.mk_eq_zero] using hx
      exact Submodule.smul_mono_left (Ideal.pow_le_self hn.ne') this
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
  have hKpow (m : ℕ) : K ≤ I ^ m • K := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Submodule.mul_smul]
      exact hKI.trans (smul_mono_right _ ih)
  -- Since `Iⁿ` kills `M ⧸ Iⁿ M`, the submodule `K ≤ Iⁿ • K` is zero.
  have h0 : I ^ n • (⊤ : Submodule R (M ⧸ (I ^ n • ⊤ : Submodule R M))) = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr x _ ↦ ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  intro x hx
  have hxK : (Submodule.Quotient.mk x : M ⧸ (I ^ n • ⊤ : Submodule R M)) ∈ K := by
    simpa [K, g, Submodule.Quotient.mk_eq_zero] using hx
  have := (hKpow n).trans (smul_mono_right _ le_top) hxK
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
