/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Veronese.Subalgebra
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integrality and finiteness over a Veronese subalgebra

A graded commutative ring is integral over each positive Veronese subalgebra. An algebra
of finite type over the base is therefore finite over its Veronese subalgebra.

The residue spans for a positive Veronese subalgebra together span the ambient algebra.

A separate finiteness criterion, for graded domains with Noetherian Veronese subalgebra,
is adapted from [Axiom Math's `MMP`](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/RingTheory/GradedAlgebra/VeroneseFinite.lean#L22-L125).
Each residue class of degrees embeds in the Veronese by multiplication with a suitable
power of a nonzero homogeneous element.
-/

public section

namespace TauCeti.GradedAlgebra

open _root_.DirectSum

section ResidueSpan

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A)

section GradedMonoid

variable [SetLike.GradedMonoid 𝒜]

/-- The `A^(d)`-submodule of `A` spanned by the components `A_n` with `n % d = i`. -/
def veroneseResidueSpan (d i : ℕ) : Submodule (veronese 𝒜 d) A :=
  Submodule.span _ {r | ∃ n, n % d = i ∧ r ∈ 𝒜 n}

variable {𝒜} in
/-- A homogeneous element belongs to the residue span of its degree modulo `d`. -/
theorem mem_veroneseResidueSpan_of_mem {d i n : ℕ} {x : A} (hx : x ∈ 𝒜 n)
    (hn : n % d = i) : x ∈ veroneseResidueSpan 𝒜 d i :=
  Submodule.subset_span ⟨n, hn, hx⟩

variable {𝒜} in
/-- The residue span is the smallest Veronese submodule containing the components of that
residue class. -/
theorem veroneseResidueSpan_le_iff {d i : ℕ} {P : Submodule (veronese 𝒜 d) A} :
    veroneseResidueSpan 𝒜 d i ≤ P ↔ ∀ n, n % d = i → ∀ x ∈ 𝒜 n, x ∈ P := by
  rw [veroneseResidueSpan, Submodule.span_le]
  exact ⟨fun h n hn x hx => h ⟨n, hn, hx⟩, fun h _ ⟨n, hn, hx⟩ => h n hn _ hx⟩

end GradedMonoid

/-- The residue spans modulo a nonzero `d` together span the entire graded algebra. -/
theorem iSup_veroneseResidueSpan_eq_top [GradedAlgebra 𝒜] {d : ℕ} (hd : d ≠ 0) :
    ⨆ i : Fin d, veroneseResidueSpan 𝒜 d i = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← sum_support_decompose 𝒜 x]
  refine Submodule.sum_mem _ fun n _ => ?_
  exact Submodule.mem_iSup_of_mem (⟨n % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin d)
    (mem_veroneseResidueSpan_of_mem (decompose 𝒜 x n).property rfl)

end ResidueSpan

section Veronese

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

variable {𝒜} in
private theorem pow_mul_mem_of_mem {d e n : ℕ} (hd : 0 < d) (hen : e % d = n % d) {t r : A}
    (ht : t ∈ 𝒜 e) (hr : r ∈ 𝒜 n) : t ^ (d - 1) * r ∈ veronese 𝒜 d := by
  have hmem : t ^ (d - 1) * r ∈ 𝒜 ((d - 1) * e + n) :=
    SetLike.mul_mem_graded (by simpa [smul_eq_mul] using SetLike.pow_mem_graded (d - 1) ht) hr
  have hdegree : (d - 1) * e + e = d * e := by
    simpa only [Nat.add_mul, Nat.one_mul] using congrArg (· * e) (Nat.sub_add_cancel hd)
  have hdvd : d ∣ (d - 1) * e + n := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      (d - 1) * e + n ≡ (d - 1) * e + e [MOD d] := Nat.ModEq.add_left _ hen.symm
      _ ≡ d * e [MOD d] := hdegree ▸ Nat.ModEq.refl _
      _ ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d e)
  obtain ⟨m, hm⟩ := hdvd
  exact mem_veronese_of_mem (hm ▸ hmem)

variable {𝒜} in
private theorem pow_mul_mem_of_mem_residueSpan {d e i : ℕ} (hd : 0 < d) (hei : e % d = i)
    {t : A} (ht : t ∈ 𝒜 e) {x : A} (hx : x ∈ veroneseResidueSpan 𝒜 d i) :
    t ^ (d - 1) * x ∈ veronese 𝒜 d := by
  induction hx using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨n, hn, hr⟩ := hr
    exact pow_mul_mem_of_mem hd (hei.trans hn.symm) ht hr
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
    exact mul_mem b.property hx

private theorem residueSpan_fg [IsDomain A] {d : ℕ} (hd : 0 < d)
    [IsNoetherianRing (veronese 𝒜 d)] (i : ℕ) : (veroneseResidueSpan 𝒜 d i).FG := by
  by_cases h : ∃ e t, e % d = i ∧ t ∈ 𝒜 e ∧ t ≠ 0
  · obtain ⟨e, t, hei, ht, ht0⟩ := h
    set B := veronese 𝒜 d
    let f : veroneseResidueSpan 𝒜 d i →ₗ[B] B :=
      { toFun x := ⟨t ^ (d - 1) * x, pow_mul_mem_of_mem_residueSpan hd hei ht x.property⟩
        map_add' x y := Subtype.ext (by simp [mul_add])
        map_smul' b x := Subtype.ext (by
          simp only [SetLike.val_smul, Subalgebra.smul_def, RingHom.id_apply,
            MulMemClass.coe_mul, smul_eq_mul]
          ring) }
    have hf : Function.Injective f := fun x y hxy =>
      Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ ht0) (congrArg Subtype.val hxy))
    exact (Submodule.fg_top _).mp
      (Submodule.fg_of_fg_map_injective f hf (IsNoetherian.noetherian _))
  · push Not at h
    have hle : veroneseResidueSpan 𝒜 d i ≤ ⊥ := veroneseResidueSpan_le_iff.mpr fun n hn x hx => by
      simpa only [Submodule.mem_bot] using h n x hn hx
    rw [eq_bot_iff.mpr hle]
    exact Submodule.fg_bot

end Veronese

/-- A graded domain `A` is a finite module over its `d`-th Veronese subalgebra `A^(d)`,
`d ≥ 1`, as soon as `A^(d)` is a Noetherian ring. -/
theorem module_finite_veronese_of_isNoetherianRing {R A : Type*} [CommSemiring R]
    [CommSemiring A] [IsDomain A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {d : ℕ} (hd : d ≠ 0) [IsNoetherianRing (veronese 𝒜 d)] :
    Module.Finite (veronese 𝒜 d) A := by
  rw [Module.finite_def, ← iSup_veroneseResidueSpan_eq_top 𝒜 hd]
  exact Submodule.fg_iSup _ fun i => residueSpan_fg 𝒜 (Nat.pos_of_ne_zero hd) i

section Integral

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- A graded commutative ring is integral over its `d`-th Veronese subalgebra for `d ≥ 1`. -/
instance isIntegral_veronese {d : ℕ} [NeZero d] : Algebra.IsIntegral (veronese 𝒜 d) A := by
  classical
  refine ⟨fun x ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  apply IsIntegral.sum
  intro n _
  apply IsIntegral.of_pow (NeZero.pos d)
  let y : veronese 𝒜 d := ⟨_, pow_mem_veronese_of_mem d (decompose 𝒜 x n).property⟩
  have hy : algebraMap (veronese 𝒜 d) A y = (decompose 𝒜 x n : A) ^ d :=
    Subalgebra.algebraMap_apply _ y
  exact hy ▸ isIntegral_algebraMap (x := y)

/-- A finite-type graded algebra is finite over its positive Veronese subalgebra. -/
instance module_finite_veronese_of_finiteType [Algebra.FiniteType R A] {d : ℕ} [NeZero d] :
    Module.Finite (veronese 𝒜 d) A := by
  have : Algebra.FiniteType (veronese 𝒜 d) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ A
  exact Algebra.IsIntegral.finite

end Integral

end TauCeti.GradedAlgebra
