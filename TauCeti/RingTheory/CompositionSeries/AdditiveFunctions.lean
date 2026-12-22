/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RingTheory.CompositionSeries.Multiplicity
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Additive functions on the submodules of a module of finite length

Let `M` be a module of finite length over a ring `R`, and let `T i` be a finite family of pairwise
non-isomorphic modules to one of which every simple `R`-module is isomorphic. Suppose that `F`
assigns to every submodule of `M` an element of a commutative monoid, that `F ⊥ = 0`, and that
`F P = F N + c i` whenever `0 → N → P → T i → 0` is exact. Then `F ⊤ = ∑ i, [M : T i] • c i`.

Only the submodules of `M` enter, so there is no universe restriction relating `M`, the family `T`
and the ring `R`, and `F` may use structure on the submodules of `M` that a general `R`-module does
not carry. This gives the dimension and the traces of a module over a `K`-algebra in terms of its
composition factors. The multiplicative counterpart, for functions defined on all modules of a
class, is `TauCeti.eq_prod_pow_jordanHolderMultiplicity_of_multiplicative`.

Completeness of the family is stated as
`∀ I : Ideal R, I.IsMaximal → ∃ i, Nonempty ((R ⧸ I) ≃ₗ[R] T i)`: every simple module is a
quotient of `R` by a maximal left ideal, so this quantifies over all simple modules without fixing
a universe for them.

## Main results

* `TauCeti.apply_top_eq_sum_jordanHolderMultiplicity_nsmul`: the formula
  `F ⊤ = ∑ i, [M : T i] • c i`.
* `TauCeti.finrank_eq_sum_jordanHolderMultiplicity_mul`: `dim M = ∑ i, [M : T i] * dim (T i)`.
* `TauCeti.trace_lsmul_eq_sum_jordanHolderMultiplicity`: `tr(a | M) = ∑ i, [M : T i] • tr(a | T i)`.
  For semisimple `M` this is `IsSemisimpleModule.trace_lsmul_eq_sum`.
-/

public section

namespace TauCeti

section Ring

variable {R M G ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
  [IsArtinian R M] [AddCommMonoid G] [Fintype ι] {T : ι → Type*} [∀ i, AddCommGroup (T i)]
  [∀ i, Module R (T i)]

/-- **An additive function is determined by its values on the composition factors.** Let `T i` be
pairwise non-isomorphic modules containing every simple module up to isomorphism, and let `F` be a
function on the submodules of a module `M` of finite length with `F ⊥ = 0`. If `F P = F N + c i`
for every exact sequence `0 → N → P → T i → 0` with `N ≤ P` submodules of `M`, then
`F ⊤ = ∑ i, [M : T i] • c i`. -/
theorem apply_top_eq_sum_jordanHolderMultiplicity_nsmul
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j))
    (hT' : ∀ I : Ideal R, I.IsMaximal → ∃ i, Nonempty ((R ⧸ I) ≃ₗ[R] T i))
    (F : Submodule R M → G) (hF : F ⊥ = 0) (c : ι → G)
    (hc : ∀ (N P : Submodule R M) (h : N ≤ P) (i : ι) (π : P →ₗ[R] T i), Function.Surjective π →
      Function.Exact (Submodule.inclusion h) π → F P = F N + c i) :
    F ⊤ = ∑ i, jordanHolderMultiplicity R M (T i) • c i := by
  classical
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R M
  have hfactor (t : Fin s.length) : ∃ i, IsCompositionFactorAt s t (T i) := by
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_subquotient s t)
    obtain ⟨i, ⟨f⟩⟩ := hT' I hI
    exact ⟨i, isCompositionFactorAt_iff.mpr ⟨e.trans f⟩⟩
  choose σ hσ using hfactor
  have hFσ (t : Fin s.length) : F (s t.succ) = F (s t.castSucc) + c (σ t) := by
    obtain ⟨e⟩ := isCompositionFactorAt_iff.mp (hσ t)
    refine hc _ _ (s.step t).le _ (e.toLinearMap ∘ₗ Submodule.mkQ _)
      (e.surjective.comp (Submodule.mkQ_surjective _)) fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  have key (k : Fin (s.length + 1)) : F (s k) = ∑ t with t.castSucc < k, c (σ t) := by
    induction k using Fin.induction with
    | zero => simpa [RelSeries.head] using (congrArg F hbot).trans hF
    | succ k ih =>
      have : (Finset.univ.filter fun t : Fin s.length ↦ t.castSucc < k.succ) =
          insert k (Finset.univ.filter fun t : Fin s.length ↦ t.castSucc < k.castSucc) := by
        ext t
        simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt]
      rw [hFσ, ih, this, Finset.sum_insert (by simp), add_comm]
  have hmult (i : ι) : jordanHolderMultiplicity R M (T i) = Fintype.card {t // σ t = i} := by
    rw [← compositionMultiplicity_eq_jordanHolderMultiplicity s hbot htop,
      compositionMultiplicity_def, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ ?_)
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hσ t⟩
    obtain ⟨e⟩ := isCompositionFactorAt_iff.mp h
    obtain ⟨f⟩ := isCompositionFactorAt_iff.mp (hσ t)
    by_contra hne
    exact (hT hne).false (f.symm.trans e)
  have hlast : F ⊤ = ∑ t, c (σ t) := by
    rw [← htop, RelSeries.last, key]
    simp [Fin.castSucc_lt_last]
  rw [hlast, ← Finset.sum_fiberwise Finset.univ σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2], Finset.sum_const,
    hmult, Fintype.card_subtype]

end Ring

section Algebra

variable {K A M ι : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
  [Module A M] [IsScalarTower K A M] [FiniteDimensional K M] [IsNoetherian A M] [IsArtinian A M]
  [Fintype ι] {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
  [∀ i, Module A (T i)] [∀ i, IsScalarTower K A (T i)]

/-- **The dimension of a module from its composition factors**: `dim M = ∑ i, [M : T i] * dim (T i)`
for pairwise non-isomorphic modules `T i` containing every simple module up to isomorphism. -/
theorem finrank_eq_sum_jordanHolderMultiplicity_mul
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[A] T j))
    (hT' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] T i)) :
    Module.finrank K M = ∑ i, jordanHolderMultiplicity A M (T i) * Module.finrank K (T i) := by
  have hfin (P : Submodule A M) : FiniteDimensional K P :=
    FiniteDimensional.finiteDimensional_submodule (P.restrictScalars K)
  have := apply_top_eq_sum_jordanHolderMultiplicity_nsmul hT hT'
    (fun N : Submodule A M ↦ Module.finrank K N) Module.finrank_zero_of_subsingleton
    (fun i ↦ Module.finrank K (T i)) fun N P h i π hπ hex ↦ ?_
  · simpa [((Submodule.topEquiv (R := A) (M := M)).restrictScalars K).finrank_eq] using this
  · have hex' : Function.Exact ((Submodule.inclusion h).restrictScalars K) (π.restrictScalars K) :=
      hex
    exact hex'.finrank_eq_add (Submodule.inclusion_injective h) hπ

/-- **The traces of a module from its composition factors**:
`tr(a | M) = ∑ i, [M : T i] • tr(a | T i)` for pairwise non-isomorphic modules `T i` containing
every simple module up to isomorphism. -/
theorem trace_lsmul_eq_sum_jordanHolderMultiplicity
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[A] T j))
    (hT' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] T i)) (a : A) :
    LinearMap.trace K M (Algebra.lsmul K K M a) = ∑ i, jordanHolderMultiplicity A M (T i) •
      LinearMap.trace K (T i) (Algebra.lsmul K K (T i) a) := by
  have hfin (P : Submodule A M) : FiniteDimensional K P :=
    FiniteDimensional.finiteDimensional_submodule (P.restrictScalars K)
  have := apply_top_eq_sum_jordanHolderMultiplicity_nsmul hT hT'
    (fun N : Submodule A M ↦ LinearMap.trace K N (Algebra.lsmul K K N a))
    (by rw [Subsingleton.elim (Algebra.lsmul K K (⊥ : Submodule A M) a) 0, map_zero])
    (fun i ↦ LinearMap.trace K (T i) (Algebra.lsmul K K (T i) a)) fun N P h i π hπ hex ↦ ?_
  · rw [← this,
      ← LinearMap.trace_conj' _ ((Submodule.topEquiv (R := A) (M := M)).restrictScalars K)]
    congr 1
  · exact LinearMap.trace_eq_add_of_exact (i := (Submodule.inclusion h).restrictScalars K)
      (π := π.restrictScalars K) (Submodule.inclusion_injective h) hπ hex
      (by ext; rfl) (by ext; simp)

end Algebra

end TauCeti
