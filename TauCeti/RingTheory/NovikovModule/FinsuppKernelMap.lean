/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.RingTheory.NovikovModule.KernelMap
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Linear maps of finite combinations given by kernels with finite rows

Let `m : S₁ → S₀ → R` be a kernel whose rows `m p` are finite combinations. It acts on finite
combinations of generators by `a ↦ ∑ₚ a(p) m(p, ·)` (`TauCeti.NovikovModule.finsuppKernelMap`).
This is the uncompleted counterpart of `TauCeti.NovikovModule.kernelMap`, and needs no potential
bound. Composites of these maps are given by composites of kernels
(`TauCeti.NovikovModule.finsuppKernelMap_comp`), a kernel of degree `c` for integer degrees on
the generators gives a map homogeneous of degree `c`
(`TauCeti.NovikovModule.isHomogeneous_finsuppKernelMap`), and a kernel homotopy between two
kernels gives a chain homotopy between their maps
(`TauCeti.NovikovModule.finsuppKernelMap_sub_finsuppKernelMap`).

## Main definitions

* `TauCeti.NovikovModule.finsuppKernelMap`: the map of finite combinations given by a kernel with
  finite rows.

## Main results

* `TauCeti.NovikovModule.kernelComp_assoc`: composing kernels with finite rows is associative.
* `TauCeti.NovikovModule.finsuppKernelMap_comp`: composition of maps is composition of kernels.
* `TauCeti.NovikovModule.isHomogeneous_finsuppKernelMap`: a kernel of degree `c` gives a map of
  degree `c`.
* `TauCeti.NovikovModule.finsuppKernelMap_sub_finsuppKernelMap`: a kernel homotopy between two
  kernels gives a chain homotopy between their maps.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovModule

section FinsuppKernelMap

variable {R S₁ S₂ S₀ : Type*} [Semiring R]

/-- The map of finite combinations given by a kernel `m` whose rows are finite combinations: it
sends `a` to `∑ₚ a(p) m(p, ·)`, and in particular the generator `p` to the row `m p`
(`TauCeti.NovikovModule.finsuppKernelMap_single`). -/
def finsuppKernelMap (m : S₁ → S₀ → R) (hm : ∀ p, (support (m p)).Finite) :
    (S₁ →₀ R) →ₗ[R] (S₀ →₀ R) :=
  Finsupp.linearCombination R fun p ↦ Finsupp.ofSupportFinite (m p) (hm p)

variable {m : S₁ → S₀ → R} {hm : ∀ p, (support (m p)).Finite}

/-- The map of a kernel sends a multiple of a generator to the same multiple of its row. -/
@[simp]
theorem finsuppKernelMap_single (p : S₁) (r : R) :
    finsuppKernelMap m hm (Finsupp.single p r) = r • Finsupp.ofSupportFinite (m p) (hm p) :=
  Finsupp.linearCombination_single R r p

/-- The coefficient of `q` in the image of `a` is `∑ₚ a(p) m(p, q)`. -/
theorem finsuppKernelMap_apply (a : S₁ →₀ R) (q : S₀) :
    finsuppKernelMap m hm a q = ∑ᶠ p, a p * m p q := by
  rw [finsuppKernelMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.ofSupportFinite_coe, smul_eq_mul]
  exact (finsum_eq_sum_of_support_subset _ fun p hp ↦ Finsupp.mem_support_iff.2
    (left_ne_zero_of_mul (Function.mem_support.1 hp))).symm

/-- **Associativity of composite kernels.** Composing kernels is associative when the rows of the
first two kernels are finite combinations; the third kernel is arbitrary. -/
theorem kernelComp_assoc {S₃ : Type*} {m' : S₀ → S₂ → R} (m'' : S₂ → S₃ → R)
    (hm : ∀ p, (support (m p)).Finite) (hm' : ∀ p, (support (m' p)).Finite) :
    kernelComp (kernelComp m m') m'' = kernelComp m (kernelComp m' m'') := by
  ext p r
  have hF {g : S₀ → R} (hg : ∀ s, g s ≠ 0 → m p s ≠ 0) : support g ⊆ (hm p).toFinset :=
    fun s hs ↦ (hm p).mem_toFinset.2 (hg s hs)
  simp only [kernelComp_apply]
  rw [finsum_eq_sum_of_support_subset _ (hF fun s ↦ left_ne_zero_of_mul),
    finsum_congr fun q ↦ by rw [finsum_mul' _ _ ((hm p).subset fun s ↦ left_ne_zero_of_mul),
      finsum_eq_sum_of_support_subset _ (hF fun s ↦ left_ne_zero_of_mul ∘ left_ne_zero_of_mul)],
    finsum_sum_comm _ (fun q s ↦ m p s * m' s q * m'' q r) fun s _ ↦
      (hm' s).subset fun q ↦ right_ne_zero_of_mul ∘ left_ne_zero_of_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_finsum' _ _ ((hm' s).subset fun q ↦ left_ne_zero_of_mul)]
  simp only [mul_assoc]

/-- **Composition of maps is composition of kernels.** -/
theorem finsuppKernelMap_comp {m' : S₀ → S₂ → R} (hm' : ∀ p, (support (m' p)).Finite) :
    finsuppKernelMap m' hm' ∘ₗ finsuppKernelMap m hm =
      finsuppKernelMap (kernelComp m m') fun _ ↦ finite_support_kernelComp (hm _) hm' := by
  refine Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_
  rw [LinearMap.comp_apply, finsuppKernelMap_single, finsuppKernelMap_single, map_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, finsuppKernelMap_apply]
  simp only [Finsupp.ofSupportFinite_coe, kernelComp_apply]

/-- **Composition of maps is composition of kernels**, on a finite combination. -/
theorem finsuppKernelMap_finsuppKernelMap {m' : S₀ → S₂ → R}
    (hm' : ∀ p, (support (m' p)).Finite) (a : S₁ →₀ R) :
    finsuppKernelMap m' hm' (finsuppKernelMap m hm a) =
      finsuppKernelMap (kernelComp m m') (fun _ ↦ finite_support_kernelComp (hm _) hm') a :=
  LinearMap.congr_fun (finsuppKernelMap_comp hm') a

/-- The map of a kernel depends only on the kernel, not on the proof that its rows are finite. -/
theorem finsuppKernelMap_congr {m' : S₁ → S₀ → R} {hm' : ∀ p, (support (m' p)).Finite}
    (h : ∀ p q, m p q = m' p q) : finsuppKernelMap m hm = finsuppKernelMap m' hm' := by
  obtain rfl : m = m' := funext fun p ↦ funext (h p)
  rfl

/-- The map of a sum of kernels is the sum of their maps. -/
theorem finsuppKernelMap_add {m' : S₁ → S₀ → R} (hm' : ∀ p, (support (m' p)).Finite) :
    finsuppKernelMap (m + m') (fun p ↦ ((hm p).union (hm' p)).subset (support_add _ _)) =
      finsuppKernelMap m hm + finsuppKernelMap m' hm' := by
  refine Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_
  simp [Finsupp.ofSupportFinite_coe, mul_add]

/-- The identity kernel gives the identity map. -/
@[simp]
theorem finsuppKernelMap_ite_eq [DecidableEq S₁] :
    finsuppKernelMap (fun p q : S₁ ↦ if p = q then (1 : R) else 0)
      (finite_support_diagonal fun _ ↦ 1) = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_
  simp [Finsupp.ofSupportFinite_coe, Finsupp.single_apply]

/-- A kernel of degree `c` sends finite combinations of generators of degree `a` to finite
combinations of generators of degree `a + c`. -/
theorem isHomogeneous_finsuppKernelMap {d₁ : S₁ → ℤ} {d₀ : S₀ → ℤ} {c : ℤ}
    (hmd : ∀ p q, m p q ≠ 0 → d₀ q = d₁ p + c) :
    LinearMap.IsHomogeneous (finsuppKernelMap m hm)
      (fun a ↦ Finsupp.supported R R {p | d₁ p = a})
      (fun a ↦ Finsupp.supported R R {q | d₀ q = a}) c := by
  rw [LinearMap.isHomogeneous_def]
  intro a x hx
  rw [Finsupp.mem_supported'] at hx ⊢
  intro q hq
  rw [finsuppKernelMap_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  by_cases hp : d₁ p = a
  · by_cases hpq : m p q = 0
    · rw [hpq, mul_zero]
    · exact (hq (show d₀ q = a + c by rw [hmd p q hpq, hp])).elim
  · rw [hx p hp, zero_mul]

end FinsuppKernelMap

section Sub

variable {R S₁ S₀ : Type*} [Ring R] {m m' k : S₁ → S₀ → R} {δ₁ : S₁ → S₁ → R}
  {δ₀ : S₀ → S₀ → R}

/-- **Chain homotopies from kernel homotopies.** If a kernel `k` is a kernel homotopy between
kernels `m` and `m'`, `m - m' = k δ₀ + δ₁ k` as composite kernels, then its map is a homotopy
between their maps on finite combinations: `m a - m' a = δ₀ (k a) + k (δ₁ a)`. -/
theorem finsuppKernelMap_sub_finsuppKernelMap (hm : ∀ p, (support (m p)).Finite)
    (hm' : ∀ p, (support (m' p)).Finite) (hk : ∀ p, (support (k p)).Finite)
    (hδ₁ : ∀ p, (support (δ₁ p)).Finite) (hδ₀ : ∀ p, (support (δ₀ p)).Finite)
    (hmk : ∀ p q, m p q - m' p q = kernelComp k δ₀ p q + kernelComp δ₁ k p q) (a : S₁ →₀ R) :
    finsuppKernelMap m hm a - finsuppKernelMap m' hm' a =
      finsuppKernelMap δ₀ hδ₀ (finsuppKernelMap k hk a) +
        finsuppKernelMap k hk (finsuppKernelMap δ₁ hδ₁ a) := by
  rw [finsuppKernelMap_finsuppKernelMap, finsuppKernelMap_finsuppKernelMap, ← LinearMap.sub_apply,
    ← LinearMap.add_apply]
  refine LinearMap.congr_fun (Finsupp.lhom_ext fun p r ↦ Finsupp.ext fun q ↦ ?_) a
  simp [Finsupp.ofSupportFinite_coe, ← mul_sub, ← mul_add, hmk]

end Sub

end NovikovModule

end TauCeti
