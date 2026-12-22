/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.RingTheory.CompositionSeries.Additivity
public import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.RingTheory.CompositionSeries.AdditiveFunctions

/-!
# The inclusion matrix of a homomorphism of finite-dimensional algebras

Let `φ : A → B` be a homomorphism of algebras over a field `K`, for instance the inclusion
`S.val` of a subalgebra `S` of `B`. Let `V i` be a family of simple `A`-modules and `W j` a family
of finite-dimensional simple `B`-modules. The *inclusion matrix* `φ.inclusionMatrix V W` has as its
`(j, i)` entry the multiplicity of `V i` in the restriction of `W j` to `A` along `φ`. When `A` and
`B` are semisimple and the two families are complete, it is the matrix of edge multiplicities of
the Bratteli diagram of the inclusion. Rows are indexed by the simple modules of the larger
algebra, as for `NonUnitalStarAlgHom.multiplicityMatrix`. That matrix is defined by ranks of
projections, for `⋆`-homomorphisms between direct sums of complex matrix algebras presented as
such; its entries are the traces of the images of minimal projections, which is what
`AlgHom.trace_lsmul_apply_eq_sum_inclusionMatrix` gives for a minimal idempotent here.

The entries are Jordan-Hölder multiplicities, so the definition, the dimension equation, the trace
equation and transitivity hold for arbitrary algebras, and no semisimplicity is assumed. For
semisimple `A` over an algebraically closed field the entries are the dimensions of the spaces of
`A`-linear maps `V i → W j`.

A family `V` of `A`-modules is taken to be complete when every quotient of `A` by a maximal left
ideal is isomorphic to some `V i`; these quotients are all the simple `A`-modules.

## Main definitions

* `AlgHom.inclusionMatrix`: the inclusion matrix of `φ : A →ₐ[K] B`.

## Main results

* `AlgHom.inclusionMatrix_id`: the identity has inclusion matrix `1`.
* `AlgHom.inclusionMatrix_comp`: **transitivity**, the inclusion matrix of a composite `A → B → C`
  is the product of the inclusion matrices of `B → C` and `A → B`.
* `AlgHom.inclusionMatrix_mulVec_finrank`: **the dimension equation**, the inclusion matrix sends
  the vector of dimensions of the `V i` to that of the `W j`.
* `AlgHom.trace_lsmul_apply_eq_sum_inclusionMatrix`: the trace of `φ a` on `W j` in terms of the
  traces of `a` on the `V i`.
* `AlgHom.apply_eq_sum_vecMul_inclusionMatrix_mul_trace` and
  `AlgHom.eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace`: **the trace-vector equation**, a
  functional on `B` with trace vector `t` restricts to the functional on `A` with trace vector
  `t ᵥ* Λ`, for `Λ` the inclusion matrix. Every tracial functional on a semisimple algebra over an
  algebraically closed field has a trace vector, by
  `IsSemisimpleRing.existsUnique_apply_eq_sum_mul_trace_lsmul`.
* `AlgHom.inclusionMatrix_apply_eq_finrank_linearMap`: the entries as dimensions of spaces of maps.
-/

public section

open Module TauCeti

namespace AlgHom

variable {K A B C : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Ring C]
  [Algebra K C] {ι κ μ : Type*}

section Definition

variable (φ : A →ₐ[K] B) (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
  (W : κ → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]

/-- The *inclusion matrix* of a homomorphism `φ : A →ₐ[K] B` with respect to a family `V` of
`A`-modules and a family `W` of finite-dimensional `B`-modules: the `(j, i)` entry is the
Jordan-Hölder multiplicity of `V i` in `W j`, regarded as an `A`-module through `φ`. For a
subalgebra `S` of `B`, use `S.val.inclusionMatrix V W`. -/
noncomputable def inclusionMatrix : Matrix κ ι ℕ :=
  .of fun j i ↦
    letI := Module.compHom (W j) φ.toRingHom
    haveI := φ.isScalarTower_compHom (M := W j)
    haveI : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
    haveI : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
    jordanHolderMultiplicity A (W j) (V i)

variable {W} in
/-- The entries of the inclusion matrix, computed with any `A`-module structure on `W j` in which
`a` acts as `φ a`. For a subalgebra this is the action Mathlib provides, and `h` holds by `rfl`. -/
theorem inclusionMatrix_apply (j : κ) [Module A (W j)] [IsNoetherian A (W j)] [IsArtinian A (W j)]
    (h : ∀ (a : A) (w : W j), a • w = φ a • w) (i : ι) :
    φ.inclusionMatrix V W j i = jordanHolderMultiplicity A (W j) (V i) := by
  obtain rfl : ‹Module A (W j)› = Module.compHom (W j) φ.toRingHom := Module.ext' _ _ h
  rfl

/-- Reindexing the two families of modules reindexes the inclusion matrix. -/
theorem submatrix_inclusionMatrix {ι' κ' : Type*} (f : κ' → κ) (g : ι' → ι) :
    (φ.inclusionMatrix V W).submatrix f g =
      φ.inclusionMatrix (fun i ↦ V (g i)) (fun j ↦ W (f j)) :=
  (rfl)

/-- Only simple modules occur in the inclusion matrix. -/
theorem inclusionMatrix_apply_eq_zero_of_not_isSimpleModule (j : κ) {i : ι}
    (h : ¬ IsSimpleModule A (V i)) : φ.inclusionMatrix V W j i = 0 := by
  let : Module A (W j) := Module.compHom (W j) φ.toRingHom
  have := φ.isScalarTower_compHom (M := W j)
  have : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
  have : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
  rw [inclusionMatrix_apply _ _ _ fun _ _ ↦ rfl]
  exact jordanHolderMultiplicity_eq_zero_of_not_isSimpleModule _ h

end Definition

section Identity

variable (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module A (V i)]
  [∀ i, IsScalarTower K A (V i)] [∀ i, FiniteDimensional K (V i)] [∀ i, IsSimpleModule A (V i)]

/-- The inclusion matrix of the identity, with respect to a family of pairwise non-isomorphic simple
modules, is the identity matrix. -/
theorem inclusionMatrix_id [DecidableEq ι] (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j)) :
    (AlgHom.id K A).inclusionMatrix V V = 1 := by
  ext j i
  rw [inclusionMatrix_apply _ _ _ fun _ _ ↦ rfl, Matrix.one_apply]
  split_ifs with h
  · subst h
    exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl A _)
  · exact jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ (hV h)

end Identity

section Composition

variable (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) [Fintype κ]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
  (W : κ → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]
  (X : μ → Type*) [∀ k, AddCommGroup (X k)] [∀ k, Module K (X k)] [∀ k, Module C (X k)]
  [∀ k, IsScalarTower K C (X k)] [∀ k, FiniteDimensional K (X k)]

/-- **Transitivity of inclusion matrices.** For `φ : A → B` and `ψ : B → C`, the inclusion matrix of
`ψ ∘ φ` is the product of those of `ψ` and `φ`, when the intermediate family `W` consists of
pairwise non-isomorphic modules and contains every simple `B`-module up to isomorphism. -/
theorem inclusionMatrix_comp (hW : Pairwise fun i j ↦ IsEmpty (W i ≃ₗ[B] W j))
    (hW' : ∀ I : Ideal B, I.IsMaximal → ∃ j, Nonempty ((B ⧸ I) ≃ₗ[B] W j)) :
    (ψ.comp φ).inclusionMatrix V X = ψ.inclusionMatrix W X * φ.inclusionMatrix V W := by
  ext k i
  let : Module B (X k) := Module.compHom (X k) ψ.toRingHom
  have := ψ.isScalarTower_compHom (M := X k)
  have : IsNoetherian B (X k) := isNoetherian_of_tower K inferInstance
  have : IsArtinian B (X k) := isArtinian_of_tower K inferInstance
  -- Every `B`-module in sight is an `A`-module through `φ`.
  let (N : Submodule B (X k)) : Module A N := Module.compHom N φ.toRingHom
  have (N : Submodule B (X k)) : IsScalarTower K A N := φ.isScalarTower_compHom
  have (N : Submodule B (X k)) : FiniteDimensional K N :=
    FiniteDimensional.finiteDimensional_submodule (N.restrictScalars K)
  have (N : Submodule B (X k)) : IsNoetherian A N := isNoetherian_of_tower K inferInstance
  have (N : Submodule B (X k)) : IsArtinian A N := isArtinian_of_tower K inferInstance
  let (j : κ) : Module A (W j) := Module.compHom (W j) φ.toRingHom
  have (j : κ) : IsScalarTower K A (W j) := φ.isScalarTower_compHom
  have (j : κ) : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
  have (j : κ) : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
  let : Module A (X k) := Module.compHom (X k) (ψ.comp φ).toRingHom
  have := (ψ.comp φ).isScalarTower_compHom (M := X k)
  have : IsNoetherian A (X k) := isNoetherian_of_tower K inferInstance
  have : IsArtinian A (X k) := isArtinian_of_tower K inferInstance
  have key := apply_top_eq_sum_jordanHolderMultiplicity_nsmul hW hW'
    (fun N : Submodule B (X k) ↦ jordanHolderMultiplicity A N (V i))
    (jordanHolderMultiplicity_eq_zero_of_subsingleton _)
    (fun j ↦ jordanHolderMultiplicity A (W j) (V i)) fun N P h j π hπ hex ↦
      jordanHolderMultiplicity_eq_add_of_exact
        ({ Submodule.inclusion h with map_smul' := fun a x ↦ rfl } : N →ₗ[A] P)
        ({ π with map_smul' := fun a x ↦ π.map_smul (φ a) x } : P →ₗ[A] W j)
        (Submodule.inclusion_injective h) hπ hex
  let e : (⊤ : Submodule B (X k)) ≃ₗ[A] X k :=
    { Submodule.topEquiv (R := B) (M := X k) with map_smul' := fun a x ↦ rfl }
  rw [jordanHolderMultiplicity_eq_of_linearEquiv e] at key
  rw [inclusionMatrix_apply _ _ _ fun _ _ ↦ rfl, key, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inclusionMatrix_apply _ _ _ fun _ _ ↦ rfl, inclusionMatrix_apply _ _ _ fun _ _ ↦ rfl,
    smul_eq_mul]

end Composition

section Dimension

variable (φ : A →ₐ[K] B) [Fintype ι]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module A (V i)]
  [∀ i, IsScalarTower K A (V i)]
  (W : κ → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]

/-- **The dimension equation.** The inclusion matrix sends the vector of dimensions of the simple
`A`-modules to the vector of dimensions of the `W j`. -/
theorem inclusionMatrix_mulVec_finrank (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hV' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] V i)) :
    (φ.inclusionMatrix V W).mulVec (fun i ↦ finrank K (V i)) = fun j ↦ finrank K (W j) := by
  ext j
  let : Module A (W j) := Module.compHom (W j) φ.toRingHom
  have := φ.isScalarTower_compHom (M := W j)
  have : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
  have : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
  rw [finrank_eq_sum_jordanHolderMultiplicity_mul (K := K) hV hV', Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inclusionMatrix_apply _ _ _ fun _ _ ↦ rfl]

/-- The trace of `φ a` on `W j` is the combination of the traces of `a` on the simple `A`-modules
`V i` whose coefficients are the `j`-th row of the inclusion matrix. -/
theorem trace_lsmul_apply_eq_sum_inclusionMatrix (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hV' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] V i)) (j : κ) (a : A) :
    LinearMap.trace K (W j) (Algebra.lsmul K K (W j) (φ a)) =
      ∑ i, φ.inclusionMatrix V W j i • LinearMap.trace K (V i) (Algebra.lsmul K K (V i) a) := by
  let : Module A (W j) := Module.compHom (W j) φ.toRingHom
  have := φ.isScalarTower_compHom (M := W j)
  have : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
  have : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
  have h : Algebra.lsmul K K (W j) (φ a) = Algebra.lsmul K K (W j) a := rfl
  rw [h, trace_lsmul_eq_sum_jordanHolderMultiplicity hV hV']
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inclusionMatrix_apply _ _ _ fun _ _ ↦ rfl]

/-- **The trace-vector equation.** If `τ b = ∑ j, t j * tr(b | W j)` for all `b : B`, then
`τ (φ a) = ∑ i, (t ᵥ* Λ) i * tr(a | V i)` for all `a : A`, where `Λ` is the inclusion matrix. -/
theorem apply_eq_sum_vecMul_inclusionMatrix_mul_trace [Fintype κ]
    (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hV' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] V i)) {τ : B → K} {t : κ → K}
    (hτ : ∀ b, τ b = ∑ j, t j * LinearMap.trace K (W j) (Algebra.lsmul K K (W j) b)) (a : A) :
    τ (φ a) = ∑ i, Matrix.vecMul t ((φ.inclusionMatrix V W).map (↑)) i *
      LinearMap.trace K (V i) (Algebra.lsmul K K (V i) a) := by
  simp only [hτ, φ.trace_lsmul_apply_eq_sum_inclusionMatrix V W hV hV', Matrix.vecMul, dotProduct,
    Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, nsmul_eq_mul, mul_assoc]
  exact Finset.sum_comm

/-- **Uniqueness in the trace-vector equation.** Over an algebraically closed field, if a functional
`τ` on `B` has trace vector `t` and its restriction to `A` along `φ` has trace vector `s`, then
`s = t ᵥ* Λ`, where `Λ` is the inclusion matrix. -/
theorem eq_vecMul_inclusionMatrix_of_apply_eq_sum_mul_trace [Fintype κ] [IsAlgClosed K]
    [∀ i, IsSimpleModule A (V i)] [∀ i, FiniteDimensional K (V i)]
    (hV : Pairwise fun i j ↦ IsEmpty (V i ≃ₗ[A] V j))
    (hV' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] V i)) {τ : B → K} {t : κ → K}
    (hτ : ∀ b, τ b = ∑ j, t j * LinearMap.trace K (W j) (Algebra.lsmul K K (W j) b)) {s : ι → K}
    (hs : ∀ a, τ (φ a) = ∑ i, s i * LinearMap.trace K (V i) (Algebra.lsmul K K (V i) a)) :
    s = Matrix.vecMul t ((φ.inclusionMatrix V W).map (↑)) := by
  refine funext fun i ↦ sub_eq_zero.mp ?_
  refine Fintype.linearIndependent_iff.mp (IsSemisimpleModule.linearIndependent_trace_lsmul
    (k := K) hV) (fun i ↦ s i - Matrix.vecMul t ((φ.inclusionMatrix V W).map (↑)) i)
    (LinearMap.ext fun a ↦ ?_) i
  simpa [sub_mul, sub_eq_zero] using
    (hs a).symm.trans (φ.apply_eq_sum_vecMul_inclusionMatrix_mul_trace V W hV hV' hτ a)

end Dimension

section Hom

variable (φ : A →ₐ[K] B) (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, Module A (V i)] [∀ i, IsScalarTower K A (V i)] [∀ i, IsSimpleModule A (V i)]
  {W : κ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, Module B (W j)]
  [∀ j, IsScalarTower K B (W j)] [∀ j, FiniteDimensional K (W j)]

/-- For a semisimple algebra `A` over an algebraically closed field, the entries of the inclusion
matrix are the dimensions of the spaces of `A`-linear maps from `V i` to `W j`. -/
theorem inclusionMatrix_apply_eq_finrank_linearMap [IsAlgClosed K] [IsSemisimpleRing A] (j : κ)
    [Module A (W j)] [IsScalarTower K A (W j)] (h : ∀ (a : A) (w : W j), a • w = φ a • w) (i : ι) :
    φ.inclusionMatrix V W j i = finrank K (V i →ₗ[A] W j) := by
  have : IsNoetherian A (W j) := isNoetherian_of_tower K inferInstance
  have : IsArtinian A (W j) := isArtinian_of_tower K inferInstance
  obtain ⟨n, Q, hQ, ⟨e⟩⟩ := IsSemisimpleModule.exists_linearEquiv_pi_submodule (R := A) (W j)
  rw [φ.inclusionMatrix_apply V j h, jordanHolderMultiplicity_eq_of_linearEquiv e,
    jordanHolderMultiplicity_pi_eq_natCard]
  by_cases hfin : FiniteDimensional K (V i)
  · exact (finrank_linearMap_eq_natCard_of_linearEquiv_pi e).symm
  -- An infinite-dimensional simple module neither embeds in `W j` nor maps to it nontrivially.
  have hinj (f : V i →ₗ[A] W j) (hf : Function.Injective f) : False :=
    hfin (.of_injective (f.restrictScalars K) hf)
  have : IsEmpty {x // Nonempty (V i ≃ₗ[A] Q x)} := ⟨fun ⟨x, ⟨f⟩⟩ ↦
    hinj ((Q x).subtype ∘ₗ f.toLinearMap) ((Q x).subtype_injective.comp f.injective)⟩
  have : Subsingleton (V i →ₗ[A] W j) := subsingleton_of_forall_eq 0 fun f ↦
    f.injective_or_eq_zero.resolve_left (hinj f)
  rw [Nat.card_of_isEmpty, finrank_zero_of_subsingleton]

end Hom

end AlgHom
