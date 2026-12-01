/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Regular.Pair

/-!
# The reflexive hull of a domain extension

Let `A ⊆ S` be an algebraic extension of domains with fraction fields `K ⊆ L`. Every `A`-linear
functional `f : S → A` extends uniquely to a `K`-linear functional `L → K`
(`TauCeti.dualExtend`). The *reflexive hull* of `S` over `A` is the set of `ℓ ∈ L` on which every
such extension takes values in `A`. Classically, for `S` finite over a Noetherian `A`, it is the
image of the double dual `Hom_A(Hom_A(S, A), A)` in `L`; this file works with the description
inside `L` and does not use that identification.

The point of the construction is that the reflexive hull is a ring: it is an `A`-subalgebra of
`L` containing `S`. If `ℓ` lies in the hull and `f` is a functional, then `x ↦ f(ℓ x)` is again a
functional on `S`, so the hull is stable under multiplication. It is finite over `A` when `A` is
Noetherian and `S` is finite, and a weakly regular pair on `A` stays weakly regular on it, as on a
dual module. Over a regular local ring of dimension two this makes the hull a finite free algebra,
which is how the direct summand theorem is proved in dimension at most two.

## Main definitions and results

* `TauCeti.dualExtend`: the `K`-linear extension `L → K` of a functional `S → A`.
* `TauCeti.reflexiveHull A K S L`: the `A`-subalgebra of `L` of elements on which the extension of
  every functional `S → A` is integral.
* `TauCeti.algebraMap_mem_reflexiveHull`: the hull contains `S`.
* `TauCeti.reflexiveHull.finite`: the hull is finite over a Noetherian `A` when `S` is finite.
* `TauCeti.reflexiveHull.isTorsionFree`: the hull is a torsion-free `A`-module.
* `TauCeti.reflexiveHull.isWeaklyRegular`: a weakly regular pair on `A` is weakly regular on the
  hull.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), §0.2.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, Proposition 1.4.1, the depth of a module of
  homomorphisms.
-/

public section

open RingTheory.Sequence Pointwise nonZeroDivisors

namespace TauCeti

variable (A K S L : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing S] [IsDomain S] [Algebra A S] [FaithfulSMul A S] [Algebra.IsAlgebraic A S]
  [Field L] [Algebra S L] [IsFractionRing S L] [Algebra A L] [IsScalarTower A S L]
  [Algebra K L] [IsScalarTower A K L]

/-- The `K`-linear extension `L → K` of an `A`-linear functional `f : S → A`, where `K` and `L`
are the fraction fields of the domains `A ⊆ S`. It is characterized by
`TauCeti.dualExtend_algebraMap`. -/
noncomputable def dualExtend (f : Module.Dual A S) : L →ₗ[K] K :=
  (Algebra.IsAlgebraic.isBaseChange_of_isFractionRing A S K L).lift (Algebra.linearMap A K ∘ₗ f)

variable {A K S L}

@[simp]
theorem dualExtend_algebraMap (f : Module.Dual A S) (s : S) :
    dualExtend A K S L f (algebraMap S L s) = algebraMap A K (f s) :=
  (Algebra.IsAlgebraic.isBaseChange_of_isFractionRing A S K L).lift_eq _ s

/-- The extension of `f ∘ (x * ·)` is the extension of `f` precomposed with multiplication by
`x`. -/
theorem dualExtend_comp_mulLeft (f : Module.Dual A S) (x : S) (ℓ : L) :
    dualExtend A K S L (f ∘ₗ LinearMap.mulLeft A x) ℓ =
      dualExtend A K S L f (algebraMap S L x * ℓ) := by
  have : dualExtend A K S L (f ∘ₗ LinearMap.mulLeft A x) =
      dualExtend A K S L f ∘ₗ LinearMap.mulLeft K (algebraMap S L x) :=
    (Algebra.IsAlgebraic.isBaseChange_of_isFractionRing A S K L).algHom_ext _ _ fun s ↦ by
      simp [← map_mul]
  exact LinearMap.congr_fun this ℓ

/-- A functional `S → K` with integral values, viewed as a functional `S → A`. -/
private noncomputable def liftDual (g : S →ₗ[A] K)
    (hg : ∀ s, g s ∈ LinearMap.range (Algebra.linearMap A K)) : Module.Dual A S :=
  (LinearEquiv.ofInjective _ (IsFractionRing.injective A K)).symm.toLinearMap ∘ₗ
    g.codRestrict _ hg

omit [IsDomain S] [FaithfulSMul A S] [Algebra.IsAlgebraic A S] in
private theorem algebraMap_liftDual (g : S →ₗ[A] K)
    (hg : ∀ s, g s ∈ LinearMap.range (Algebra.linearMap A K)) (s : S) :
    algebraMap A K (liftDual g hg s) = g s :=
  LinearEquiv.ofInjective_symm_apply (h := IsFractionRing.injective A K) _ (g.codRestrict _ hg s)

variable (A K S L)

/-- The *reflexive hull* of a domain `S` over a subring `A`, inside the fraction field `L` of `S`:
the elements `ℓ ∈ L` such that, for every `A`-linear functional `f : S → A`, the `K`-linear
extension of `f` to `L` takes an integral value at `ℓ`. It is an `A`-subalgebra of `L` containing
`S`. -/
noncomputable def reflexiveHull : Subalgebra A L where
  carrier := {ℓ | ∀ f : Module.Dual A S, IsLocalization.IsInteger A (dualExtend A K S L f ℓ)}
  mul_mem' {ℓ ℓ'} hℓ hℓ' f := by
    -- The functional `x ↦ f(ℓ x)` on `S` takes integral values, and `f(ℓ ℓ')` is its value at `ℓ'`.
    let g : S →ₗ[A] K := ((dualExtend A K S L f ∘ₗ LinearMap.mulLeft K ℓ).restrictScalars A) ∘ₗ
      (IsScalarTower.toAlgHom A S L).toLinearMap
    have hg (s : S) : g s ∈ LinearMap.range (Algebra.linearMap A K) := by
      obtain ⟨a, ha⟩ := hℓ (f ∘ₗ LinearMap.mulLeft A s)
      exact ⟨a, by simpa [g, dualExtend_comp_mulLeft, mul_comm] using ha⟩
    have hext : dualExtend A K S L (liftDual g hg) =
        dualExtend A K S L f ∘ₗ LinearMap.mulLeft K ℓ :=
      (Algebra.IsAlgebraic.isBaseChange_of_isFractionRing A S K L).algHom_ext _ _
        fun s ↦ by simp [algebraMap_liftDual, g]
    simpa [hext] using hℓ' (liftDual g hg)
  add_mem' hℓ hℓ' f := by
    simpa using IsLocalization.isInteger_add (hℓ f) (hℓ' f)
  algebraMap_mem' r f := ⟨f (algebraMap A S r), by
    rw [IsScalarTower.algebraMap_apply A S L, dualExtend_algebraMap]⟩

variable {A K S L}

theorem mem_reflexiveHull_iff {ℓ : L} : ℓ ∈ reflexiveHull A K S L ↔
    ∀ f : Module.Dual A S, IsLocalization.IsInteger A (dualExtend A K S L f ℓ) :=
  Iff.rfl

/-- The reflexive hull of `S` contains `S`. -/
theorem algebraMap_mem_reflexiveHull (s : S) : algebraMap S L s ∈ reflexiveHull A K S L :=
  fun f ↦ ⟨f s, (dualExtend_algebraMap f s).symm⟩

variable (A K S L)

/-- The inclusion of `S` into its reflexive hull, as an `A`-algebra map. -/
noncomputable def toReflexiveHull : S →ₐ[A] reflexiveHull A K S L :=
  (IsScalarTower.toAlgHom A S L).codRestrict _ algebraMap_mem_reflexiveHull

variable {A K S L}

@[simp]
theorem coe_toReflexiveHull (s : S) : (toReflexiveHull A K S L s : L) = algebraMap S L s :=
  (rfl)

namespace reflexiveHull

/-- The reflexive hull is a torsion-free `A`-module, being contained in the field `L`. -/
instance isTorsionFree : Module.IsTorsionFree A (reflexiveHull A K S L) :=
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 <| by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  inferInstance

/-- The reflexive hull of a finite extension of a Noetherian domain is finite. If `d • c_i` are
integral functionals on `S`, for `c_i` the coordinates of a `K`-basis `b` of `L`, then `d` times
the hull lies in the `A`-span of `b`. -/
instance finite [IsNoetherianRing A] [Module.Finite A S] :
    Module.Finite A (reflexiveHull A K S L) := by
  have : Module.Finite K L := .of_isLocalization A S A⁰
  let b := Module.Free.chooseBasis K L
  let ι := (IsScalarTower.toAlgHom A S L).toLinearMap
  -- A common denominator `d` for the coordinates of elements of `S`.
  let N : Submodule A K := ⨆ i, LinearMap.range ((b.coord i).restrictScalars A ∘ₗ ι)
  have hN : N.FG := Submodule.fg_iSup _ fun i ↦ Submodule.fg_range _
  obtain ⟨d, hd, hint⟩ := FractionalIdeal.isFractional_of_fg (S := A⁰) hN
  have hcoord (i) (s : S) : d • b.coord i (algebraMap S L s) ∈
      LinearMap.range (Algebra.linearMap A K) := by
    obtain ⟨a, ha⟩ := hint _ (Submodule.mem_iSup_of_mem i ⟨s, rfl⟩)
    exact ⟨a, ha⟩
  let f (i) : Module.Dual A S :=
    liftDual (d • (b.coord i).restrictScalars A ∘ₗ ι) (hcoord i)
  have hf (i) : dualExtend A K S L (f i) = d • b.coord i :=
    (Algebra.IsAlgebraic.isBaseChange_of_isFractionRing A S K L).algHom_ext _ _ fun s ↦ by
      simp only [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', dualExtend_algebraMap]
      exact (algebraMap_liftDual _ (hcoord i) s).trans (by simp [ι])
  -- Multiplication by `d` embeds the hull into the span of `b`.
  let span := Submodule.span A (Set.range b)
  have : IsNoetherian A span :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range b))
  have hmem (ℓ : reflexiveHull A K S L) : d • (ℓ : L) ∈ span := by
    have hℓ (i) : IsLocalization.IsInteger A (d • b.coord i ℓ) := by
      simpa [hf] using ℓ.property (f i)
    choose a ha using hℓ
    rw [← b.sum_repr (ℓ : L), Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have : d • (b.repr ℓ i • b i) = a i • b i := by
      rw [← IsScalarTower.smul_assoc, ← algebraMap_smul K (a i), ha, Module.Basis.coord_apply]
    exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hd0 : algebraMap A L d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact (map_ne_zero _).2 (IsLocalization.map_units K ⟨d, hd⟩).ne_zero
  let φ : reflexiveHull A K S L →ₗ[A] span :=
    { toFun ℓ := ⟨d • (ℓ : L), hmem ℓ⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp [smul_comm d] }
  refine .of_injective φ fun ℓ ℓ' h ↦ Subtype.ext ?_
  have h' : d • (ℓ : L) = d • (ℓ' : L) := congrArg Subtype.val h
  rw [Algebra.smul_def, Algebra.smul_def] at h'
  exact mul_left_cancel₀ hd0 h'

/-- A weakly regular pair on `A` is weakly regular on the reflexive hull of `S`, as it is on any
dual module. -/
theorem isWeaklyRegular {x y : A} (h : IsWeaklyRegular A [x, y]) :
    IsWeaklyRegular (reflexiveHull A K S L) [x, y] := by
  obtain ⟨hx, hy⟩ := (isWeaklyRegular_cons_iff A x [y]).1 h
  rw [isWeaklyRegular_singleton_iff, isSMulRegular_quotSMulTop_iff] at hy
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  have hx0 : algebraMap A K x ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 fun h0 ↦ ?_
    exact one_ne_zero (hx (by simp [h0] : x • (1 : A) = x • 0))
  have hxL : algebraMap A L x ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact (map_ne_zero _).2 hx0
  refine (isWeaklyRegular_cons_iff _ x [y]).2 ⟨fun ℓ ℓ' hℓ ↦ Subtype.ext ?_, ?_⟩
  · have h' : x • (ℓ : L) = x • (ℓ' : L) := congrArg Subtype.val hℓ
    rw [Algebra.smul_def, Algebra.smul_def] at h'
    exact mul_left_cancel₀ hxL h'
  rw [isWeaklyRegular_singleton_iff, isSMulRegular_quotSMulTop_iff]
  intro m c hmc
  -- The quotient `m / x` lies in the hull, by regularity of `y` on `A ⧸ x A`.
  have hmem : (algebraMap A L x)⁻¹ * (m : L) ∈ reflexiveHull A K S L := by
    intro f
    obtain ⟨a, ha⟩ := m.property f
    obtain ⟨a', ha'⟩ := c.property f
    have hmc' : x • (c : L) = y • (m : L) := congrArg Subtype.val hmc
    have : x * a' = y * a := IsFractionRing.injective A K <| by
      have := congrArg (dualExtend A K S L f) hmc'
      rw [← algebraMap_smul K x, ← algebraMap_smul K y, map_smul, map_smul, ← ha, ← ha'] at this
      simpa only [smul_eq_mul, map_mul] using this
    obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      (hy a a' (by simpa [smul_eq_mul] using this))
    refine ⟨b, ?_⟩
    rw [IsScalarTower.algebraMap_apply A K L, ← map_inv₀, ← Algebra.smul_def, map_smul, ← ha,
      ← hb]
    simp only [smul_eq_mul, map_mul, inv_mul_cancel_left₀ hx0]
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨⟨_, hmem⟩, Submodule.mem_top, ?_⟩
  ext
  simp [Algebra.smul_def, mul_inv_cancel_left₀ hxL]

end reflexiveHull

end TauCeti
