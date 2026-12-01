/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Coherent.Basic

import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Coherence from the Artin–Rees property and two charts

An ideal `I` of a commutative ring `R` has the *Artin–Rees property* (`Ideal.IsArtinRees`) if for
every inclusion `M ⊆ N` of finitely generated `R`-modules the `I`-adic topology of `N` induces the
`I`-adic topology of `M`: for every `n` there is `c` with `I ^ c N ∩ M ⊆ I ^ n M`. By the
Artin–Rees lemma every ideal of a Noetherian ring has it (`Ideal.isArtinRees_of_isNoetherianRing`).
The property is weaker than Noetherianity, and it replaces Noetherianity in coherence arguments
for non-Noetherian rings.

The main result is a criterion for coherence (Bhatt–Morrow–Scholze, Lemma 3.27): if `f ∈ R` is a
nonzerodivisor such that `(f)` has the Artin–Rees property, and both "charts" `R[1/f]` and
`R ⧸ (f)` are coherent, then `R` is coherent (`TauCeti.IsCoherentRing.of_isArtinRees`).

## Main definitions

* `Ideal.IsArtinRees I`: the Artin–Rees property of the ideal `I`.

## Main results

* `Ideal.isArtinRees_of_isNoetherianRing`: every ideal of a Noetherian ring has the Artin–Rees
  property.
* `Module.IsCoherent.quotient_span_singleton_pow`: if `f` is a nonzerodivisor and `R ⧸ (f)` is a
  coherent `R`-module, then so is `R ⧸ (f ^ n)` for every `n`.
* `TauCeti.IsCoherentRing.of_isArtinRees`: a ring is coherent if, for a nonzerodivisor `f` with the
  Artin–Rees property, `R[1/f]` and `R ⧸ (f)` are coherent.

## Implementation notes

To show that the kernel `K` of `g : Rᵐ → R` is finitely generated, coherence of `R[1/f]` gives a
finitely generated `K₀ ≤ K` such that `K / K₀` is `f`-power torsion, and coherence of the
`R`-modules `R ⧸ (f ^ c)` (`Module.IsCoherent.quotient_span_singleton_pow`), with the Artin–Rees
property for `range g ⊆ R`, gives a finitely generated `K₁ ≤ K` with `K ⊆ K₁ + f • K`. The
Artin–Rees property for `K₀ + K₁ ⊆ Rᵐ` bounds the `f`-power torsion of `Rᵐ ⧸ (K₀ + K₁)`, which
forces `K = K₀ + K₁`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), §3.4, Lemma 3.27.
-/

public section

open Submodule

open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

namespace Ideal

/-- An ideal `I` of `R` has the *Artin–Rees property* if for every finitely generated submodule
`M` of a finitely generated `R`-module `N`, the `I`-adic topology of `N` induces the `I`-adic
topology of `M`: for every `n` there is `c` with `I ^ c • N ∩ M ≤ I ^ n • M`. -/
def IsArtinRees (I : Ideal R) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] (M : Submodule R N), M.FG →
    ∀ n : ℕ, ∃ c : ℕ, I ^ c • ⊤ ⊓ M ≤ I ^ n • M

/-- **Artin–Rees lemma**: every ideal of a Noetherian ring has the Artin–Rees property. -/
theorem isArtinRees_of_isNoetherianRing [IsNoetherianRing R] (I : Ideal R) : I.IsArtinRees := by
  intro N _ _ _ M _ n
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul M
  refine ⟨n + k, ?_⟩
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel]
  exact smul_mono_right _ inf_le_right

end Ideal

/-- If `f` is a nonzerodivisor of `R` and `R ⧸ (f)` is a coherent `R`-module, then `R ⧸ (f ^ n)` is
a coherent `R`-module for every `n`: it is an iterated extension of copies of `R ⧸ (f)`. -/
theorem Module.IsCoherent.quotient_span_singleton_pow {f : R} (hf : f ∈ nonZeroDivisors R)
    [Module.IsCoherent R (R ⧸ Ideal.span {f})] (n : ℕ) :
    Module.IsCoherent R (R ⧸ Ideal.span {f ^ n}) := by
  induction n with
  | zero =>
    have : Subsingleton (R ⧸ Ideal.span {f ^ 0}) := by
      rw [pow_zero, Ideal.span_singleton_one]
      infer_instance
    infer_instance
  | succ n ih =>
    -- The short exact sequence `0 → R ⧸ (f ^ n) → R ⧸ (f ^ (n + 1)) → R ⧸ (f) → 0`, whose first
    -- map is multiplication by `f`.
    have hle : Ideal.span {f ^ n} ≤
        Submodule.comap (LinearMap.mulLeft R f) (Ideal.span {f ^ (n + 1)}) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        LinearMap.mulLeft_apply, ← pow_succ']
      exact Ideal.subset_span rfl
    let φ := Submodule.mapQ _ _ (LinearMap.mulLeft R f) hle
    let ψ := Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr
      (dvd_pow_self f n.succ_ne_zero))
    refine Module.IsCoherent.of_exact_middle φ ψ ?_ (Submodule.factor_surjective _) ?_
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨x⟩ hx
      have hx : f * x ∈ Ideal.span {f ^ (n + 1)} := (Submodule.Quotient.mk_eq_zero _).mp hx
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx
      refine (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩)
      rw [pow_succ', mul_left_comm] at hy
      exact (mul_cancel_left_mem_nonZeroDivisors hf).mp hy
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ⟨fun hz ↦ ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
        exact ⟨Submodule.Quotient.mk x, by
          rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, mul_comm]⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [← hy, Submodule.mapQ_apply, ← Submodule.mkQ_apply, Submodule.factor_mk,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mulLeft_apply]
        exact Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self f)

namespace TauCeti

/-- If `f` is a nonzerodivisor of `R`, `K₂` is a finitely generated submodule of `Rᵐ` such that
every element of a submodule `K` has a multiple `f ^ k • x` in `K₂` and is congruent modulo `f • K`
to an element of `K₂`, and `(f)` has the Artin–Rees property, then `K ≤ K₂`. -/
private theorem le_of_isArtinRees {m : ℕ} {f : R} (hf : f ∈ nonZeroDivisors R)
    (hAR : (Ideal.span {f}).IsArtinRees) {K K₂ : Submodule R (Fin m → R)} (hK₂ : K₂.FG)
    (hpow : ∀ x ∈ K, ∃ k : ℕ, f ^ k • x ∈ K₂) (hmod : ∀ x ∈ K, ∃ y ∈ K, x - f • y ∈ K₂) :
    K ≤ K₂ := by
  obtain ⟨c, hc⟩ := hAR (Fin m → R) K₂ hK₂ 1
  -- The `f`-power torsion of `Rᵐ ⧸ K₂` is killed by `f ^ c`.
  have hsat (y : Fin m → R) (k : ℕ) (hy : f ^ (k + c) • y ∈ K₂) : f ^ c • y ∈ K₂ := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      refine ih ?_
      have hmem : f ^ (k + 1 + c) • y ∈ Ideal.span {f} ^ c • (⊤ : Submodule R (Fin m → R)) := by
        rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, add_comm, pow_add,
          mul_smul]
        exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
      have h := hc ⟨hmem, hy⟩
      rw [pow_one, Submodule.ideal_span_singleton_smul] at h
      obtain ⟨z, hz, hzy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
      have : f ^ (k + c) • y = z := by
        funext i
        have := congrFun hzy i
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [add_right_comm, pow_succ', mul_assoc] at this
        exact ((mul_cancel_left_mem_nonZeroDivisors hf).mp this).symm
      exact this ▸ hz
  have hpowc (x : Fin m → R) (hx : x ∈ K) : f ^ c • x ∈ K₂ := by
    obtain ⟨k, hk⟩ := hpow x hx
    refine hsat x k ?_
    rw [add_comm, pow_add, mul_smul]
    exact K₂.smul_mem _ hk
  -- Iterating `K ⊆ K₂ + f • K` gives `K ⊆ K₂ + f ^ j • K` for every `j`.
  have hiter (j : ℕ) (x : Fin m → R) (hx : x ∈ K) : ∃ y ∈ K, x - f ^ j • y ∈ K₂ := by
    induction j generalizing x with
    | zero => exact ⟨x, hx, by simp⟩
    | succ j ih =>
      obtain ⟨y, hy, hxy⟩ := ih x hx
      obtain ⟨y', hy', hyy'⟩ := hmod y hy
      refine ⟨y', hy', ?_⟩
      have : x - f ^ (j + 1) • y' = (x - f ^ j • y) + f ^ j • (y - f • y') := by
        rw [smul_sub, smul_smul, ← pow_succ]
        abel
      rw [this]
      exact K₂.add_mem hxy (K₂.smul_mem _ hyy')
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hiter c x hx
  simpa using K₂.add_mem hxy (hpowc y hy)

/-- If `R[1/f]` is coherent, then for every `g : Rᵐ → R` there is a finitely generated
`K₀ ≤ ker g` such that every element of `ker g` has a multiple `f ^ k • x` in `K₀`. -/
private theorem exists_fg_le_ker_pow_smul_mem {f : R} (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S] [IsCoherentRing S] {m : ℕ} (g : (Fin m → R) →ₗ[R] R) :
    ∃ K₀ ≤ LinearMap.ker g, K₀.FG ∧ ∀ x ∈ LinearMap.ker g, ∃ k : ℕ, f ^ k • x ∈ K₀ := by
  let φ := TensorProduct.mk R S (Fin m → R) 1
  -- Localization commutes with kernels, and the localized kernel is finitely generated.
  have hloc : ((LinearMap.ker g).localized' S (Submonoid.powers f) φ).FG := by
    rw [LinearMap.localized'_ker_eq_ker_localizedMap S (Submonoid.powers f) φ
      (Algebra.linearMap R S) g]
    have : Module.IsCoherent S (S ⊗[R] (Fin m → R)) :=
      IsCoherentRing.isCoherent_of_finitePresentation
    exact Module.Finite.iff_fg.mp inferInstance
  obtain ⟨K₀, hK₀K, hK₀, hK₀eq⟩ :=
    ((LinearMap.ker g).fg_localized'_iff S (Submonoid.powers f) φ).mp hloc
  refine ⟨K₀, hK₀K, hK₀, fun x hx ↦ ?_⟩
  have hφx : φ x ∈ K₀.localized' S (Submonoid.powers f) φ := by
    rw [hK₀eq, map_mem_localized'_iff]
    exact ⟨1, by simpa using hx⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (map_mem_localized'_iff S _ _ _ _).mp hφx
  exact ⟨k, hk⟩

/-- If `f` is a nonzerodivisor of `R` with the Artin–Rees property and `R ⧸ (f)` is coherent, then
for every `g : Rᵐ → R` there is a finitely generated `K₁ ≤ ker g` such that every element of
`ker g` is congruent modulo `f • ker g` to an element of `K₁`. -/
private theorem exists_fg_le_ker_sub_smul_mem {f : R} [IsCoherentRing (R ⧸ Ideal.span {f})]
    (hf : f ∈ nonZeroDivisors R) (hAR : (Ideal.span {f}).IsArtinRees) {m : ℕ}
    (g : (Fin m → R) →ₗ[R] R) :
    ∃ K₁ ≤ LinearMap.ker g, K₁.FG ∧
      ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, x - f • y ∈ K₁ := by
  obtain ⟨c, hc⟩ := hAR R (LinearMap.range g) (Submodule.fg_range g) 1
  have : Module.IsCoherent R (R ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.isCoherent_iff (Submodule.fg_span_singleton f)).mp inferInstance
  have := Module.IsCoherent.quotient_span_singleton_pow hf c
  -- The kernel `J` of `Rᵐ → R ⧸ (f ^ c)` is finitely generated, and for every `t ∈ J` we have
  -- `g t ∈ range g ∩ (f ^ c) ⊆ f • range g`.
  let J := LinearMap.ker ((Ideal.span {f ^ c}).mkQ ∘ₗ g)
  obtain ⟨T, hT⟩ : J.FG := (Module.isCoherent_iff_forall_fg_ker.mp this).2 m _
  have hgen (t : Fin m → R) (ht : t ∈ J) : ∃ z, t - f • z ∈ LinearMap.ker g := by
    have hmem : g t ∈ Ideal.span {f} ^ c • ⊤ ⊓ LinearMap.range g := by
      refine ⟨?_, LinearMap.mem_range_self g t⟩
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
        ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp ht))
      exact ⟨a, trivial, by simp [← ha, mul_comm]⟩
    have h := hc hmem
    rw [pow_one, Submodule.ideal_span_singleton_smul] at h
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
    exact ⟨z, by simp [← hz]⟩
  choose! z hz using hgen
  set K₁ := span R ((fun t ↦ t - f • z t) '' T)
  have hK₁K : K₁ ≤ LinearMap.ker g := span_le.mpr <| by
    rintro _ ⟨t, ht, rfl⟩
    exact hz t (hT ▸ subset_span ht)
  -- Every `x ∈ J` is congruent modulo `f` to an element of `K₁`.
  have hJ (x : Fin m → R) (hx : x ∈ J) : ∃ y, x - f • y ∈ K₁ := by
    rw [← hT] at hx
    induction hx using Submodule.span_induction with
    | mem t ht => exact ⟨z t, subset_span ⟨t, ht, rfl⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨ya, hya⟩ := ha
      obtain ⟨yb, hyb⟩ := hb
      exact ⟨ya + yb, by simpa [smul_add, add_sub_add_comm] using add_mem hya hyb⟩
    | smul r a _ ha =>
      obtain ⟨ya, hya⟩ := ha
      exact ⟨r • ya, by simpa [smul_sub, smul_comm r f] using smul_mem _ r hya⟩
  refine ⟨K₁, hK₁K, fg_span (T.finite_toSet.image _), fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hJ x (by simp [J, LinearMap.mem_ker.mp hx])
  -- Since `f • y = x - (x - f • y) ∈ ker g` and `f` is a nonzerodivisor, `y ∈ ker g`.
  have hfy : f * g y = 0 := by simpa using sub_mem hx (hK₁K hy)
  exact ⟨y, (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp (by rwa [mul_comm]), hy⟩

/-- **Coherence from the Artin–Rees property and two charts** (Bhatt–Morrow–Scholze, Lemma 3.27).
Let `f` be a nonzerodivisor of `R` such that the ideal `(f)` has the Artin–Rees property. If the
localization `S = R[1/f]` and the quotient `R ⧸ (f)` are coherent rings, then `R` is coherent. -/
theorem IsCoherentRing.of_isArtinRees {f : R} (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S] [IsCoherentRing S] [IsCoherentRing (R ⧸ Ideal.span {f})]
    (hf : f ∈ nonZeroDivisors R) (hAR : (Ideal.span {f}).IsArtinRees) : IsCoherentRing R := by
  rw [isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun m g ↦ ?_⟩
  -- The chart `R[1/f]` gives `K₀` with `ker g ⊆ K₀ : f ^ ∞`, the chart `R ⧸ (f)` gives `K₁` with
  -- `ker g ⊆ K₁ + f • ker g`, and the Artin–Rees property for `K₀ + K₁` gives `ker g = K₀ + K₁`.
  obtain ⟨K₀, hK₀K, hK₀, hpow⟩ := exists_fg_le_ker_pow_smul_mem (f := f) S g
  obtain ⟨K₁, hK₁K, hK₁, hmod⟩ := exists_fg_le_ker_sub_smul_mem hf hAR g
  have hK : LinearMap.ker g = K₀ ⊔ K₁ := le_antisymm
    (le_of_isArtinRees hf hAR (hK₀.sup hK₁)
      (fun x hx ↦ (hpow x hx).imp fun _ hk ↦ mem_sup_left hk)
      (fun x hx ↦ (hmod x hx).imp fun _ ⟨hy, hxy⟩ ↦ ⟨hy, mem_sup_right hxy⟩))
    (sup_le hK₀K hK₁K)
  exact hK ▸ hK₀.sup hK₁

end TauCeti
