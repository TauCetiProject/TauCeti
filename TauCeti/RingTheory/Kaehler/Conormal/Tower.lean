/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.Kaehler

/-!
# Conormal modules of a quotient of a smooth algebra over a ring with the same quotient

Let `A → P → B` be ring homomorphisms such that `A → B` is surjective, with kernels
`I = ker (A → B)` and `J = ker (P → B)`. The sequence

`0 → I/I² → J/J² → B ⊗[P] Ω[P⁄A] → 0`,

whose first map is induced by `A → P` and whose second map sends the class of `x` to `1 ⊗ dx`, is
right exact, and it is exact when `P` is formally smooth over `A`. Geometrically, `B` is a closed
subscheme of `Spec A` which lifts to a closed subscheme of the smooth `Spec A`-scheme `Spec P`. This
file states the three parts of the exactness for elements of the ideals `I` and `J`.

## Main results

* `KaehlerDifferential.mem_ker_sq_of_algebraMap_mem_ker_sq`: exactness on the left, for `P` formally
  smooth over `A`;
* `KaehlerDifferential.exists_mem_ker_sub_algebraMap_mem_ker_sq`: exactness in the middle;
* `KaehlerDifferential.exists_mem_ker_one_tmul_D_eq`: exactness on the right.

## References

* [The Stacks Project, Tag 06AB](https://stacks.math.columbia.edu/tag/06AB)
-/

public section

open TensorProduct

namespace KaehlerDifferential

variable {A P B : Type*} [CommRing A] [CommRing P] [CommRing B] [Algebra A P] [Algebra P B]
  [Algebra A B] [IsScalarTower A P B]

/-- Let `A → P → B` with `P` formally smooth over `A` and `A → B` surjective. If `a` lies in
`I = ker (A → B)` and its image in `P` lies in the square of `ker (P → B)`, then `a` lies in `I²`:
the map from the conormal module of `A → B` to that of `P → B` is injective. -/
theorem mem_ker_sq_of_algebraMap_mem_ker_sq [Algebra.FormallySmooth A P]
    (hf : Function.Surjective (algebraMap A B)) {a : A}
    (ha : algebraMap A P a ∈ RingHom.ker (algebraMap P B) ^ 2) :
    a ∈ RingHom.ker (algebraMap A B) ^ 2 := by
  let f := Algebra.ofId A B
  have hker : RingHom.ker f.kerSquareLift.toRingHom ^ 2 = ⊥ :=
    (congrArg (· ^ 2) f.ker_kerSquareLift).trans (Ideal.cotangentIdeal_square _)
  have hsurj : Function.Surjective f.kerSquareLift := fun s ↦ by
    obtain ⟨p, rfl⟩ := hf s
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  -- Lift `P → B` along the square-zero extension `A/I² → B`.
  let g := Algebra.FormallySmooth.liftOfSurjective (IsScalarTower.toAlgHom A P B) f.kerSquareLift
    hsurj ⟨2, hker⟩
  have hg : f.kerSquareLift.comp g = IsScalarTower.toAlgHom A P B :=
    AlgHom.ext <| Algebra.FormallySmooth.liftOfSurjective_apply _ _ hsurj _
  have hle : RingHom.ker (algebraMap P B) ≤
      (RingHom.ker f.kerSquareLift.toRingHom).comap g.toRingHom := fun x hx ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker]
    exact (DFunLike.congr_fun hg x).trans hx
  have h0 : g.toRingHom (algebraMap A P a) = 0 := by
    have h := Ideal.le_comap_pow g.toRingHom 2 (Ideal.pow_right_mono hle 2 ha)
    rwa [hker, Ideal.mem_comap, Ideal.mem_bot] at h
  have h1 : algebraMap A (A ⧸ RingHom.ker f.toRingHom ^ 2) a = 0 := (g.commutes a).symm.trans h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

omit [IsScalarTower A P B] in
/-- If `Q → B` is a surjection of `A`-algebras with square-zero kernel and a section `g`, then an
element of a ring `P` over `Q` lying in `ker (P → B)` whose differential vanishes in
`B ⊗[P] Ω[P⁄A]` maps to zero in `Q`. -/
private theorem algebraMap_eq_zero_of_one_tmul_D_eq_zero {Q : Type*} [CommRing Q] [Algebra A Q]
    [Algebra P Q] [Algebra Q B] [IsScalarTower P Q B] [IsScalarTower A Q B] [IsScalarTower A P Q]
    (hsq : RingHom.ker (algebraMap Q B) ^ 2 = ⊥) (g : B →ₐ[A] Q)
    (hg : (IsScalarTower.toAlgHom A Q B).comp g = AlgHom.id A B) {x : P}
    (hx : x ∈ RingHom.ker (algebraMap P B)) (hd : (1 : B) ⊗ₜ[P] D A P x = 0) :
    algebraMap P Q x = 0 := by
  -- The section makes `ker (Q → B) → B ⊗[Q] Ω[Q⁄A]` injective.
  have hl := retractionOfSectionOfKerSqZero_comp_kerToTensor g hsq hg
  have hxQ : algebraMap P Q x ∈ RingHom.ker (algebraMap Q B) := by
    rw [RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
    exact hx
  let φ : Ω[P⁄A] →ₗ[P] B ⊗[Q] Ω[Q⁄A] :=
    ((TensorProduct.mk Q B Ω[Q⁄A] 1).restrictScalars P).comp (map A A P Q)
  have hdQ : (1 : B) ⊗ₜ[Q] D A Q (algebraMap P Q x) = 0 := by
    have h := congrArg (φ.liftBaseChange B) hd
    simpa [φ] using h
  have h := congr($hl ⟨algebraMap P Q x, hxQ⟩)
  rw [LinearMap.comp_apply, kerToTensor_apply, hdQ, map_zero] at h
  exact (congrArg Subtype.val h).symm

/-- If `K` contains the square of `ker (P → B)`, then `P/K → B` has square-zero kernel. -/
private theorem ker_algebraMap_quotient_sq_eq_bot {K : Ideal P} [Algebra (P ⧸ K) B]
    [IsScalarTower P (P ⧸ K) B] (hJK : RingHom.ker (algebraMap P B) ^ 2 ≤ K) :
    RingHom.ker (algebraMap (P ⧸ K) B) ^ 2 = ⊥ := by
  have hker : RingHom.ker (algebraMap (P ⧸ K) B) ≤
      (RingHom.ker (algebraMap P B)).map (Ideal.Quotient.mk K) := fun y hy ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.mem_map_of_mem _ ?_
    rwa [RingHom.mem_ker, IsScalarTower.algebraMap_apply P (P ⧸ K) B]
  refine eq_bot_iff.mpr ((Ideal.pow_right_mono hker 2).trans ?_)
  rw [← Ideal.map_pow, ← Ideal.map_quotient_self K]
  exact Ideal.map_mono hJK

omit [Algebra P B] [IsScalarTower A P B] in
/-- If `P/K → B` is a map of `P`-algebras, where `K` contains the image of `ker (A → B)` and
`A → B` is surjective, then `B = A / ker (A → B) → P/K` is a section of it. -/
private theorem exists_section_quotient (hf : Function.Surjective (algebraMap A B)) {K : Ideal P}
    [Algebra (P ⧸ K) B] [IsScalarTower A (P ⧸ K) B]
    (hIK : RingHom.ker (algebraMap A B) ≤ K.comap (algebraMap A P)) :
    ∃ g : B →ₐ[A] P ⧸ K, (IsScalarTower.toAlgHom A (P ⧸ K) B).comp g = AlgHom.id A B := by
  have hI (a : A) (ha : a ∈ RingHom.ker (Algebra.ofId A B : A →+* B)) :
      Algebra.ofId A (P ⧸ K) a = 0 := by
    rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply A P (P ⧸ K)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIK ha)
  refine ⟨(Ideal.Quotient.liftₐ _ _ hI).comp
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hf).symm.toAlgHom,
    AlgHom.ext fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  exact AlgHom.commutes _ a

/-- An element `x` of `J = ker (P → B)` with `1 ⊗ dx = 0` in `B ⊗[P] Ω[P⁄A]` lies in every ideal
`K ≤ J` that contains `J²` and the image of `ker (A → B)`, for `A → B` surjective. -/
private theorem mem_of_one_tmul_D_eq_zero (hf : Function.Surjective (algebraMap A B)) {K : Ideal P}
    (hKJ : K ≤ RingHom.ker (algebraMap P B)) (hJK : RingHom.ker (algebraMap P B) ^ 2 ≤ K)
    (hIK : RingHom.ker (algebraMap A B) ≤ K.comap (algebraMap A P)) {x : P}
    (hx : x ∈ RingHom.ker (algebraMap P B)) (hd : (1 : B) ⊗ₜ[P] D A P x = 0) : x ∈ K := by
  -- `P/K` is a square-zero extension of `B`, split by `B = A/I → P/K`.
  let : Algebra (P ⧸ K) B := (Ideal.Quotient.lift K (algebraMap P B) hKJ).toAlgebra
  have : IsScalarTower P (P ⧸ K) B := .of_algebraMap_eq fun p ↦ rfl
  have : IsScalarTower A (P ⧸ K) B := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A P B, IsScalarTower.algebraMap_apply A P (P ⧸ K),
      ← IsScalarTower.algebraMap_apply P (P ⧸ K) B]
  obtain ⟨g, hg⟩ := exists_section_quotient hf hIK
  exact Ideal.Quotient.eq_zero_iff_mem.mp <|
    algebraMap_eq_zero_of_one_tmul_D_eq_zero (ker_algebraMap_quotient_sq_eq_bot hJK) g hg hx hd

/-- Let `A → P → B` with `A → B` surjective. If `x` lies in `J = ker (P → B)` and
`1 ⊗ dx = 0` in `B ⊗[P] Ω[P⁄A]`, then `x` is congruent modulo `J²` to the image of an element of
`ker (A → B)`. -/
theorem exists_mem_ker_sub_algebraMap_mem_ker_sq (hf : Function.Surjective (algebraMap A B))
    {x : P} (hx : x ∈ RingHom.ker (algebraMap P B)) (hd : (1 : B) ⊗ₜ[P] D A P x = 0) :
    ∃ a ∈ RingHom.ker (algebraMap A B),
      x - algebraMap A P a ∈ RingHom.ker (algebraMap P B) ^ 2 := by
  let I := RingHom.ker (algebraMap A B)
  let J := RingHom.ker (algebraMap P B)
  have hIJ : I.map (algebraMap A P) ≤ J := Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
    exact ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp <|
    mem_of_one_tmul_D_eq_zero hf (sup_le (Ideal.pow_le_self two_ne_zero) hIJ) le_sup_left
      (Ideal.map_le_iff_le_comap.mp le_sup_right) hx hd
  -- An element of `IP` is congruent modulo `J²` to an element of `I`.
  have key : ∀ z ∈ I.map (algebraMap A P), ∃ a ∈ I, z - algebraMap A P a ∈ J ^ 2 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨a, ha, by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha, ha'⟩ := hz
      obtain ⟨b, hb, hb'⟩ := hw
      exact ⟨a + b, add_mem ha hb, by simpa [add_sub_add_comm] using add_mem ha' hb'⟩
    | smul p z _ hz =>
      obtain ⟨a, ha, ha'⟩ := hz
      obtain ⟨c, hc⟩ := hf (algebraMap P B p)
      refine ⟨c * a, Ideal.mul_mem_left _ _ ha, ?_⟩
      have hpc : p - algebraMap A P c ∈ J := by
        rw [RingHom.mem_ker, map_sub, ← IsScalarTower.algebraMap_apply, hc, sub_self]
      have haJ : algebraMap A P a ∈ J := hIJ (Ideal.mem_map_of_mem _ ha)
      have : p • z - algebraMap A P (c * a) =
          p * (z - algebraMap A P a) + (p - algebraMap A P c) * algebraMap A P a := by
        rw [smul_eq_mul, map_mul]
        ring
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ ha') (pow_two J ▸ Ideal.mul_mem_mul hpc haJ)
  obtain ⟨a, ha, ha'⟩ := key z hz
  exact ⟨a, ha, by simpa [add_sub_assoc] using add_mem hy ha'⟩

/-- Let `A → P → B` with `A → B` surjective. Every element of `B ⊗[P] Ω[P⁄A]` is `1 ⊗ dx` for an
element `x` of `ker (P → B)`. -/
theorem exists_mem_ker_one_tmul_D_eq (hf : Function.Surjective (algebraMap A B))
    (y : B ⊗[P] Ω[P⁄A]) :
    ∃ x ∈ RingHom.ker (algebraMap P B), (1 : B) ⊗ₜ[P] D A P x = y := by
  have hfP : Function.Surjective (algebraMap P B) := fun b ↦ by
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨algebraMap A P a, (IsScalarTower.algebraMap_apply A P B a).symm⟩
  obtain ⟨ω, rfl⟩ := TensorProduct.mk_surjective P Ω[P⁄A] B hfP y
  have hω : ω ∈ Submodule.span P (Set.range (D A P)) := span_range_derivation A P ▸ trivial
  induction hω using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨p, rfl⟩ := h
    obtain ⟨a, ha⟩ := hf (algebraMap P B p)
    refine ⟨p - algebraMap A P a, ?_, by simp⟩
    rw [RingHom.mem_ker, map_sub, ← IsScalarTower.algebraMap_apply, ha, sub_self]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add ω η _ _ hω hη =>
    obtain ⟨x, hx, hx'⟩ := hω
    obtain ⟨y, hy, hy'⟩ := hη
    exact ⟨x + y, add_mem hx hy, by rw [map_add, tmul_add, hx', hy', map_add]⟩
  | smul p ω _ hω =>
    obtain ⟨x, hx, hx'⟩ := hω
    refine ⟨p * x, Ideal.mul_mem_left _ _ hx, ?_⟩
    rw [Derivation.leibniz, tmul_add, ← smul_tmul x, map_smul, ← hx', tmul_smul]
    simp [Algebra.smul_def, RingHom.mem_ker.mp hx]

end KaehlerDifferential
