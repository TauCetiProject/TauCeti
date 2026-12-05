/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RepresentationTheory.GrothendieckGroup.CompositionFactors
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Multiplicative functions and Jordan–Hölder multiplicities

Two interfaces around the Jordan–Hölder multiplicity `[M : S] = jordanHolderMultiplicity R M S`.

The first is categorical: over an Artinian ring, the multiplicity is additive in a short
exact sequence of finitely generated modules, and consequently a product of constants
raised to the multiplicities, `M ↦ ∏ i, c i ^ [M : S i]`, is multiplicative in short exact
sequences.

The second evaluates a multiplicative function along a composition series. Let `Δ` be a
group, `z : Δ`, `ℓ : ℕ` and `R` a ring, and let `φ` assign to every `R[Δ]`-module a
nonnegative rational number, multiplicative in the short exact sequences whose middle term
is finite, killed by `ℓ`, and on which `MonoidAlgebra.of R Δ z` fixes no nonzero vector —
the multiplicativity hypothesis of `TauCeti.eq_one_of_multiplicative_of_eq_one_of_higman`.
For such a module `M`, `φ` is the product of its values on the composition factors:
`φ M = ∏ i, φ (S i) ^ [M : S i]`, the product over any family `S` of pairwise nonisomorphic
modules that exhausts the simple modules of the class; the members of `S` that occur as
composition factors inherit the class properties along the exhaustiveness isomorphism, so
neither simplicity nor the class properties of the family itself are hypotheses.

## Main results

* `TauCeti.jordanHolderMultiplicity_eq_add_of_shortExact`: additivity of the multiplicity
  in a short exact sequence of finitely generated modules over an Artinian ring.
* `TauCeti.prod_pow_jordanHolderMultiplicity_eq_mul_of_shortExact`: multiplicativity of
  `M ↦ ∏ i, c i ^ [M : S i]` in short exact sequences.
* `TauCeti.eq_of_linearEquiv_of_multiplicative`: a multiplicative `φ` with `φ 0 = 1` takes
  the same value on isomorphic modules, when the target lies in the class.
* `TauCeti.eq_prod_pow_jordanHolderMultiplicity_of_multiplicative`: the product formula
  `φ M = ∏ i, φ (S i) ^ [M : S i]` along a composition series.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject
open scoped MonoidAlgebra

universe u v w

/-! ### Additivity in short exact sequences of finitely generated modules -/

section Artinian

variable {R : Type u} [Ring R] [IsArtinianRing R]

/-- **Additivity of the Jordan–Hölder multiplicity in a short exact sequence** of finitely
generated modules over an Artinian ring: `[X₂ : T] = [X₁ : T] + [X₃ : T]`. This is the
`FGModuleCat` form of `TauCeti.jordanHolderMultiplicity_eq_add_of_exact`: the inclusion of
the finitely generated modules into all modules preserves and reflects short exactness, so
the statement is the type-level additivity applied to the image complex. -/
theorem jordanHolderMultiplicity_eq_add_of_shortExact
    {S : ShortComplex (FGModuleCat.{u} R)} (hS : S.ShortExact) (T : FGModuleCat.{u} R) :
    jordanHolderMultiplicity R S.X₂ T =
      jordanHolderMultiplicity R S.X₁ T + jordanHolderMultiplicity R S.X₃ T := by
  have hι : (ModuleCat.isFG.{u} R).ι = forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) := rfl
  let _ : PreservesFiniteColimits (ModuleCat.isFG.{u} R).ι :=
    hι.symm ▸ (inferInstance :
      PreservesFiniteColimits (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)))
  let _ : PreservesFiniteLimits (ModuleCat.isFG.{u} R).ι :=
    hι.symm ▸ (inferInstance :
      PreservesFiniteLimits (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)))
  have hS' : (S.map (ModuleCat.isFG R).ι).ShortExact :=
    (ShortExact.shortExact_map_iff (ModuleCat.isFG R).ι).mpr hS
  have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS'.exact
  exact jordanHolderMultiplicity_eq_add_of_exact (S.map (ModuleCat.isFG R).ι).f.hom
    (S.map (ModuleCat.isFG R).ι).g.hom hS'.moduleCat_injective_f
    hS'.moduleCat_surjective_g hexact

/-- **Multiplicativity of a product of powers of multiplicities.** For constants `c i` in a
commutative monoid, the function `M ↦ ∏ i, c i ^ [M : S i]` is multiplicative in short
exact sequences of finitely generated modules over an Artinian ring: its value on the
middle term is the product of its values on the two ends. -/
theorem prod_pow_jordanHolderMultiplicity_eq_mul_of_shortExact {β : Type w} [CommMonoid β]
    {I : Type v} [Fintype I] (c : I → β) (S : I → FGModuleCat.{u} R)
    {T : ShortComplex (FGModuleCat.{u} R)} (hT : T.ShortExact) :
    (∏ i, c i ^ jordanHolderMultiplicity R T.X₂ (S i)) =
      (∏ i, c i ^ jordanHolderMultiplicity R T.X₁ (S i)) *
        ∏ i, c i ^ jordanHolderMultiplicity R T.X₃ (S i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← pow_add, jordanHolderMultiplicity_eq_add_of_shortExact hT]

end Artinian

/-! ### Multiplicative functions along a composition series -/

section Multiplicative

variable {R : Type u} [Ring R] {Δ : Type} [Group Δ] {z : Δ} {ℓ : ℕ}
variable {φ : ModuleCat.{v} R[Δ] → ℚ≥0}

/-- The multiplicativity hypothesis on `φ`, in the form in which it is consumed here: `φ`
is multiplicative in the short exact sequences of `R[Δ]`-modules whose middle term is
finite, killed by `ℓ`, and on which `MonoidAlgebra.of R Δ z` fixes no nonzero vector. -/
abbrev MultiplicativeInClass (z : Δ) (ℓ : ℕ) (φ : ModuleCat.{v} R[Δ] → ℚ≥0) : Prop :=
  ∀ S : ShortComplex (ModuleCat.{v} R[Δ]), S.ShortExact → Finite S.X₂ →
    (∀ m : S.X₂, ℓ • m = 0) →
    (∀ m : S.X₂, MonoidAlgebra.of R Δ z • m = m → m = 0) →
    φ S.X₂ = φ S.X₁ * φ S.X₃

/-- **A multiplicative function is invariant under isomorphism**, at modules of the class:
if `φ` is multiplicative in short exact sequences with middle term in the class and
`φ 0 = 1`, then isomorphic modules `X ≃ₗ[R[Δ]] Y` with `Y` in the class have the same
value. The isomorphism is the first map of the short exact sequence
`0 → X → Y → 0 → 0`. -/
theorem eq_of_linearEquiv_of_multiplicative (h_mul : MultiplicativeInClass z ℓ φ) (hφ0 : φ 0 = 1)
    {X Y : Type v} [AddCommGroup X] [Module R[Δ] X] [AddCommGroup Y] [Module R[Δ] Y]
    (e : X ≃ₗ[R[Δ]] Y) (hfinY : Finite Y) (hℓY : ∀ m : Y, ℓ • m = 0)
    (hzY : ∀ m : Y, MonoidAlgebra.of R Δ z • m = m → m = 0) :
    φ (ModuleCat.of R[Δ] X) = φ (ModuleCat.of R[Δ] Y) := by
  let S : ShortComplex (ModuleCat.{v} R[Δ]) :=
    ShortComplex.mk (ModuleCat.ofHom e.toLinearMap)
      (0 : ModuleCat.of R[Δ] Y ⟶ 0) (by simp)
  have hS : S.ShortExact := by
    have : Subsingleton S.X₃ := ModuleCat.subsingleton_of_isZero (isZero_zero _)
    apply ModuleCat.shortComplex_shortExact
    · intro y
      constructor
      · intro _
        exact ⟨e.symm y, e.apply_symm_apply y⟩
      · intro _
        exact Subsingleton.elim _ _
    · exact e.injective
    · intro y
      exact ⟨0, Subsingleton.elim _ _⟩
  have h : φ (ModuleCat.of R[Δ] Y) = φ (ModuleCat.of R[Δ] X) * φ 0 :=
    h_mul S hS hfinY hℓY hzY
  rw [hφ0, mul_one] at h
  exact h.symm

/-- **A multiplicative function is `1` on the zero module of the class**: a module with a
single element, finite, killed by `ℓ` and fixing no nonzero vector under
`MonoidAlgebra.of R Δ z`, has value `1`, provided `φ 0 = 1` — the short exact sequence
`0 → 0 → M → 0 → 0` is exact because every element of `M` is `0`. -/
theorem eq_one_of_subsingleton_of_multiplicative (h_mul : MultiplicativeInClass z ℓ φ)
    (hφ0 : φ 0 = 1) {M : Type v} [AddCommGroup M] [Module R[Δ] M] [Subsingleton M]
    (hfinM : Finite M) (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0) :
    φ (ModuleCat.of R[Δ] M) = 1 := by
  let S : ShortComplex (ModuleCat.{v} R[Δ]) :=
    ShortComplex.mk (0 : (0 : ModuleCat.{v} R[Δ]) ⟶ ModuleCat.of R[Δ] M)
      (0 : ModuleCat.of R[Δ] M ⟶ 0) (by simp)
  have hS : S.ShortExact := by
    have : Subsingleton S.X₁ := ModuleCat.subsingleton_of_isZero (isZero_zero _)
    have : Subsingleton S.X₃ := ModuleCat.subsingleton_of_isZero (isZero_zero _)
    apply ModuleCat.shortComplex_shortExact
    · intro x
      constructor
      · intro _
        exact ⟨0, Subsingleton.elim _ _⟩
      · intro _
        exact Subsingleton.elim _ _
    · intro x y _
      exact Subsingleton.elim _ _
    · intro y
      exact ⟨0, Subsingleton.elim _ _⟩
  have h : φ (ModuleCat.of R[Δ] M) = φ 0 * φ 0 := h_mul S hS hfinM hℓM hzM
  rw [hφ0, one_mul] at h
  exact h

end Multiplicative

end TauCeti

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject
open scoped MonoidAlgebra

universe u v w

section Step

variable {R : Type u} [Ring R] {Δ : Type} [Group Δ] {z : Δ} {ℓ : ℕ}
variable {φ : ModuleCat.{v} R[Δ] → ℚ≥0} {I : Type w} [Fintype I] (S : I → Type v)
variable [∀ i, AddCommGroup (S i)] [∀ i, Module R[Δ] (S i)]

/-- The product of the values `φ (S i)` raised to the multiplicities of a simple module
`M ⧸ N` is the single value at the family member isomorphic to it: the multiplicity of
`S i` in `M ⧸ N` is `1` at that member and `0` at every other, the family being pairwise
nonisomorphic. -/
private theorem prod_pow_jordanHolderMultiplicity_quotient
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    {M : Type v} [AddCommGroup M] [Module R[Δ] M] (N : Submodule R[Δ] M)
    [IsSimpleModule R[Δ] (M ⧸ N)] {i₀ : I} (e : (M ⧸ N) ≃ₗ[R[Δ]] S i₀) :
    (∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] (M ⧸ N) (S i)) =
      φ (ModuleCat.of R[Δ] (S i₀)) := by
  classical
  have hmultQ : ∀ i, jordanHolderMultiplicity R[Δ] (M ⧸ N) (S i) = if i = i₀ then 1 else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ e
    · refine jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        ⟨fun e' ↦ ?_⟩
      exact (hnoniso (fun h ↦ hi h.symm)).elim (e.symm.trans e')
  rw [Finset.prod_eq_single i₀]
  · simp only [hmultQ i₀, ite_true, pow_one]
  · intro i _ hi
    simp only [hmultQ i, hi, ite_false, pow_zero]
  · simp

/-- The induction step for `TauCeti.eq_prod_pow_jordanHolderMultiplicity_of_multiplicative`:
if the product formula holds for a submodule `N` of `M` with simple quotient, and the
modules `S i` of the class exhaust the simple modules of the class, then it holds
for `M`. The short exact sequence `0 → N → M → M ⧸ N → 0` has both ends in the class, by
`ShortComplex.ShortExact.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self`. -/
theorem eq_prod_pow_jordanHolderMultiplicity_of_step (h_mul : MultiplicativeInClass z ℓ φ)
    (hφ0 : φ 0 = 1)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module R[Δ] T], IsSimpleModule R[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[R[Δ]] S i))
    {M : Type v} [AddCommGroup M] [Module R[Δ] M] [Finite M] (N : Submodule R[Δ] M)
    [IsSimpleModule R[Δ] (M ⧸ N)] (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0)
    (ih : (∀ m : N, ℓ • m = 0) →
      (∀ m : N, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      φ (ModuleCat.of R[Δ] N) =
        ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] N (S i)) :
    φ (ModuleCat.of R[Δ] M) =
      ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) := by
  classical
  let T : ShortComplex (ModuleCat.{v} R[Δ]) :=
    ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ) (by
      ext x
      simp)
  have hexact : Function.Exact N.subtype N.mkQ :=
    (LinearMap.exact_iff).mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
  have hT : T.ShortExact :=
    ModuleCat.shortComplex_shortExact _ hexact
      (Submodule.injective_subtype N) (Submodule.mkQ_surjective N)
  have : Finite T.X₂ := inferInstance
  have hclass := hT.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self
    (a := MonoidAlgebra.of R Δ z) hℓM hzM
  obtain ⟨⟨_hfinN, hℓN, hzN⟩, ⟨hfinQ, hℓQ, hzQ⟩⟩ := hclass
  have ih' := ih hℓN hzN
  have hφ : φ (ModuleCat.of R[Δ] M) =
      φ (ModuleCat.of R[Δ] N) * φ (ModuleCat.of R[Δ] (M ⧸ N)) :=
    h_mul T hT inferInstance hℓM hzM
  obtain ⟨i₀, ⟨e⟩⟩ := hexhaustive (M ⧸ N) inferInstance hfinQ hℓQ hzQ
  have hfinSi : Finite (S i₀) := Finite.of_equiv _ e.toEquiv
  have hℓSi : ∀ m : S i₀, ℓ • m = 0 := fun m ↦ by
    obtain ⟨q, rfl⟩ := e.surjective m
    rw [← map_nsmul, hℓQ, map_zero]
  have hzSi : ∀ m : S i₀, MonoidAlgebra.of R Δ z • m = m → m = 0 := fun m hm ↦ by
    obtain ⟨q, rfl⟩ := e.surjective m
    have hq : MonoidAlgebra.of R Δ z • q = q := by
      apply e.injective
      rw [map_smul]
      exact hm
    simp [hzQ q hq]
  have hφQ : φ (ModuleCat.of R[Δ] (M ⧸ N)) = φ (ModuleCat.of R[Δ] (S i₀)) :=
    eq_of_linearEquiv_of_multiplicative h_mul hφ0 e hfinSi hℓSi hzSi
  have hprodQ : (∏ i, φ (ModuleCat.of R[Δ] (S i)) ^
      jordanHolderMultiplicity R[Δ] (M ⧸ N) (S i)) = φ (ModuleCat.of R[Δ] (S i₀)) :=
    prod_pow_jordanHolderMultiplicity_quotient S hnoniso N e
  calc φ (ModuleCat.of R[Δ] M) = φ (ModuleCat.of R[Δ] N) * φ (ModuleCat.of R[Δ] (M ⧸ N)) := hφ
    _ = (∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] N (S i)) *
        φ (ModuleCat.of R[Δ] (S i₀)) := by rw [ih', hφQ]
    _ = ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) := by
        rw [← hprodQ, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_add]
        exact congrArg _ (jordanHolderMultiplicity_eq_add_of_exact N.subtype N.mkQ
          (Submodule.injective_subtype N) (Submodule.mkQ_surjective N) hexact).symm

end Step

section Main

variable {R : Type u} [Ring R] {Δ : Type} [Group Δ] {z : Δ} {ℓ : ℕ}
variable {φ : ModuleCat.{v} R[Δ] → ℚ≥0} {I : Type w} [Fintype I] (S : I → Type v)
variable [∀ i, AddCommGroup (S i)] [∀ i, Module R[Δ] (S i)]

private theorem eq_prod_pow_jordanHolderMultiplicity_aux (h_mul : MultiplicativeInClass z ℓ φ)
    (hφ0 : φ 0 = 1)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module R[Δ] T], IsSimpleModule R[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[R[Δ]] S i)) :
    ∀ (M : Type v) [AddCommGroup M] [Module R[Δ] M], IsFiniteLength R[Δ] M →
      ∀ (_hfin : Finite M) (_hℓ : ∀ m : M, ℓ • m = 0)
        (_hz : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0),
        φ (ModuleCat.of R[Δ] M) =
          ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) := by
  intro M _ _ h
  induction h with
  | of_subsingleton =>
      intro hfin hℓ hz
      rw [eq_one_of_subsingleton_of_multiplicative h_mul hφ0 hfin hℓ hz]
      simp [jordanHolderMultiplicity_eq_zero_of_subsingleton]
  | @of_simple_quotient M _ _ N _ _ ih =>
      intro hfin hℓ hz
      exact eq_prod_pow_jordanHolderMultiplicity_of_step S h_mul hφ0 hnoniso
        hexhaustive N hℓ hz (fun hℓN hzN ↦ ih inferInstance hℓN hzN)

/-- **The product formula for a multiplicative function along a composition series.** Let
`φ` assign to every `R[Δ]`-module a nonnegative rational number, multiplicative in the
short exact sequences whose middle term is finite, killed by `ℓ`, and on which
`MonoidAlgebra.of R Δ z` fixes no nonzero vector, and with `φ 0 = 1`. Let `S` be a family
of pairwise nonisomorphic `R[Δ]`-modules exhausting the simple modules with those three
properties: every simple module that is finite, killed by `ℓ` and on which
`MonoidAlgebra.of R Δ z` fixes no nonzero vector is isomorphic to some `S i` (which then
inherits the three properties along the isomorphism, so no hypotheses on the family
itself are needed). Then every finite `R[Δ]`-module `M` killed by `ℓ` and on which
`MonoidAlgebra.of R Δ z` fixes no nonzero vector satisfies
`φ M = ∏ i, φ (S i) ^ [M : S i]`: the value of `φ` on `M` is the product of its values on
the composition factors of `M`, each repeated with its Jordan–Hölder multiplicity. -/
theorem eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (h_mul : MultiplicativeInClass z ℓ φ)
    (hφ0 : φ 0 = 1)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module R[Δ] T], IsSimpleModule R[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[R[Δ]] S i))
    (M : ModuleCat.{v} R[Δ]) [Finite M] (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0) :
    φ M = ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) :=
  eq_prod_pow_jordanHolderMultiplicity_aux S h_mul hφ0 hnoniso hexhaustive
    M (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    inferInstance hℓM hzM

end Main

end TauCeti
