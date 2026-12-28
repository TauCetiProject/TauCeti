/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.GeneralizedContraction
public import TauCeti.LinearAlgebra.SymmetricPower.CurryLeft
public import TauCeti.RingTheory.FittingIdeal.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.RingTheory.FittingIdeal.ExteriorPower
import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# The differentials of the Eagon–Northcott complex

For a linear map `φ : F → G` of modules over a commutative ring `A` and a natural number `n`, this
file constructs the terms and the differentials of the Eagon–Northcott complex
`⋯ → ⋀ⁿ⁺¹F ⊗ (Sym¹G)^∨ ⊗ (⋀ⁿG)^∨ → ⋀ⁿF ⊗ (Sym⁰G)^∨ ⊗ (⋀ⁿG)^∨ → A`
as linear maps. The last differential is given by `⋀ⁿφ`. The others split one vector off a wedge,
apply `φ` to it, and let the result act on the linear forms on `SymⁱG` by `(g l)(s) = l(g s)`.
For finite projective `G` the duals `(SymⁱG)^∨` are the divided powers of `G^∨`. In general they
can't be replaced by the symmetric powers `Symⁱ(G^∨)`.

Two consecutive differentials compose to zero because contractions of a wedge anticommute, while
the elements of `G` act on linear forms in any order. At the last step the composite factors
through `⋀ⁿ⁺¹φ`, so there one needs `⋀ⁿ⁺¹G = 0`.

## Main definitions

* `LinearMap.exteriorSymmetricDualDifferential φ k i`: the map
  `⋀ᵏ⁺¹F ⊗ (Symⁱ⁺¹G)^∨ → ⋀ᵏF ⊗ (SymⁱG)^∨`.
* `TauCeti.EagonNorthcottTerm A F G n i`: the term `⋀ⁿ⁺ⁱF ⊗ (SymⁱG)^∨ ⊗ (⋀ⁿG)^∨`.
* `LinearMap.eagonNorthcottTermDifferential φ n i`: the differential between two such terms.
* `LinearMap.eagonNorthcottFirstDifferential φ n`: the last map of the complex, to `A`.

## Main results

* `LinearMap.eagonNorthcottTermDifferential_comp_self` and
  `LinearMap.eagonNorthcottFirstDifferential_comp_termDifferential`: consecutive differentials
  compose to zero.
* `LinearMap.eagonNorthcottTermDifferential_comp_termMap` and
  `LinearMap.eagonNorthcottFirstDifferential_comp_termMap`: naturality in `F` and `G`.
* `LinearMap.range_eagonNorthcottFirstDifferential`: for projective `G`, the image of the last
  differential is the ideal of `n × n` minors of `φ`.

## References

* J. A. Eagon, D. G. Northcott, *Ideals defined by matrices and a certain complex associated with
  them*, Proc. Roy. Soc. London Ser. A **269** (1962), 188–204.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge Tracts in Mathematics 149,
  Cambridge University Press, 2003, (6.1.6) and (6.1.7).
-/

public section

noncomputable section

open Module
open scoped TensorProduct

variable {A F G F' G' : Type*} [CommRing A] [AddCommGroup F] [Module A F]
  [AddCommGroup G] [Module A G] [AddCommGroup F'] [Module A F'] [AddCommGroup G'] [Module A G']

namespace TauCeti

/-- The term `⋀ⁿ⁺ⁱF ⊗ (SymⁱG)^∨ ⊗ (⋀ⁿG)^∨` of index `i + 1` in the Eagon–Northcott complex. -/
abbrev EagonNorthcottTerm (A F G : Type*) [CommRing A] [AddCommGroup F] [Module A F]
    [AddCommGroup G] [Module A G] (n i : ℕ) : Type _ :=
  (⋀[A]^(n + i) F ⊗[A] Dual A (Sym[A]^i G)) ⊗[A] Dual A (⋀[A]^n G)

/-- The additive group underlying a term, obtained from its module structure. Instance search does
not find the group structure of this iterated tensor product, because the additive monoid of an
exterior power, a submodule, does not unify with that of its additive group at instance
transparency. -/
instance EagonNorthcottTerm.instAddCommGroup (n i : ℕ) :
    AddCommGroup (EagonNorthcottTerm A F G n i) :=
  Module.addCommMonoidToAddCommGroup A

/-- The map of terms `⋀ⁿ⁺ⁱf ⊗ (Symⁱg)^∨ ⊗ (⋀ⁿg)^∨` induced by linear maps `f : F → F'` and
`g : G' → G`. -/
def EagonNorthcottTerm.map (f : F →ₗ[A] F') (g : G' →ₗ[A] G) (n i : ℕ) :
    EagonNorthcottTerm A F G n i →ₗ[A] EagonNorthcottTerm A F' G' n i :=
  TensorProduct.map (TensorProduct.map (exteriorPower.map (n + i) f)
    (SymmetricPower.map g).dualMap) (exteriorPower.map n g).dualMap

/-- The value of the map of terms on `z ⊗ μ`. -/
@[simp]
theorem EagonNorthcottTerm.map_tmul (f : F →ₗ[A] F') (g : G' →ₗ[A] G) (n i : ℕ)
    (z : ⋀[A]^(n + i) F ⊗[A] Dual A (Sym[A]^i G)) (μ : Dual A (⋀[A]^n G)) :
    map f g n i (z ⊗ₜ μ) =
      TensorProduct.map (exteriorPower.map (n + i) f) (SymmetricPower.map g).dualMap z ⊗ₜ
        (μ ∘ₗ exteriorPower.map n g) :=
  (rfl)

/-- The pair of identities induces the identity of a term. -/
@[simp]
theorem EagonNorthcottTerm.map_id (n i : ℕ) :
    map (A := A) (LinearMap.id (M := F)) (LinearMap.id (M := G)) n i = LinearMap.id := by
  simp [EagonNorthcottTerm.map]

/-- The map of terms induced by composites is the composite of the maps of terms. -/
theorem EagonNorthcottTerm.map_comp {F'' G'' : Type*} [AddCommGroup F''] [Module A F'']
    [AddCommGroup G''] [Module A G''] (f : F →ₗ[A] F') (g : G' →ₗ[A] G) (f' : F' →ₗ[A] F'')
    (g' : G'' →ₗ[A] G') (n i : ℕ) :
    map (f' ∘ₗ f) (g ∘ₗ g') n i = map f' g' n i ∘ₗ map f g n i := by
  simp [EagonNorthcottTerm.map, ← TensorProduct.map_comp, exteriorPower.map_comp,
    SymmetricPower.map_comp, LinearMap.dualMap_comp_dualMap]

end TauCeti

namespace LinearMap

/-- Two linear maps out of `⋀ᵏF ⊗ N` are equal if they agree on the tensors
`(v₁ ∧ ⋯ ∧ vₖ) ⊗ n`. -/
private theorem ext_ιMulti_tmul {N P : Type*} [AddCommMonoid N] [Module A N] [AddCommMonoid P]
    [Module A P] {k : ℕ} {f g : ⋀[A]^k F ⊗[A] N →ₗ[A] P}
    (h : ∀ v n, f (exteriorPower.ιMulti A k v ⊗ₜ n) = g (exteriorPower.ιMulti A k v ⊗ₜ n)) :
    f = g := by
  refine LinearMap.ext fun z ↦ ?_
  rw [← (TensorProduct.comm A N (⋀[A]^k F)).apply_symm_apply z]
  induction (TensorProduct.comm A N (⋀[A]^k F)).symm z
    using TensorProduct.inductionOn_tmul_ιMulti with
  | tmul n v => simpa using h v n
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Removing two entries of `v` in all possible ways, with signs, and evaluating a symmetric
bilinear map at them gives zero, since the two orders of removal cancel. -/
private theorem sum_sum_removeNth_eq_zero {N P : Type*} [AddCommMonoid N] [Module A N]
    [AddCommGroup P] [Module A P] {k : ℕ} {β : F →ₗ[A] F →ₗ[A] N} (hβ : ∀ u w, β u w = β w u)
    (T : N →ₗ[A] ⋀[A]^k F →ₗ[A] P) (v : Fin (k + 2) → F) :
    ∑ j : Fin (k + 2), (-1 : A) ^ (j : ℕ) • ∑ j' : Fin (k + 1), (-1 : A) ^ (j' : ℕ) •
      T (β (v j) (j.removeNth v j'))
        (exteriorPower.ιMulti A k (j'.removeNth (j.removeNth v))) = 0 := by
  have h := congr($(AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (f := β.compr₂ (exteriorPower.alternatingMapLinearEquiv.symm.toLinearMap ∘ₗ T))
      fun u w ↦ by simp [hβ u w]) v)
  simpa [AlternatingMap.alternatizeUncurryFin_apply, ← Int.cast_smul_eq_zsmul A] using h

/-- The case of `sum_sum_removeNth_eq_zero` in which the removed entries are recorded in a second
tensor factor. -/
private theorem sum_sum_removeNth_tmul_eq_zero {N : Type*} [AddCommMonoid N] [Module A N]
    {k : ℕ} {β : F →ₗ[A] F →ₗ[A] N} (hβ : ∀ u w, β u w = β w u) (v : Fin (k + 2) → F) :
    ∑ j : Fin (k + 2), (-1 : A) ^ (j : ℕ) • ∑ j' : Fin (k + 1), (-1 : A) ^ (j' : ℕ) •
      (exteriorPower.ιMulti A k (j'.removeNth (j.removeNth v)) ⊗ₜ[A]
        β (v j) (j.removeNth v j')) = 0 := by
  have h := sum_sum_removeNth_eq_zero (P := ⋀[A]^k F ⊗[A] N) hβ
    (TensorProduct.mk A (⋀[A]^k F) N).flip v
  simpa only [LinearMap.flip_apply, TensorProduct.mk_apply] using h

section Strand

variable (φ : F →ₗ[A] G) (k i : ℕ)

/-- The differential `⋀ᵏ⁺¹F ⊗ (Symⁱ⁺¹G)^∨ → ⋀ᵏF ⊗ (SymⁱG)^∨` of a linear map `φ : F → G`. It
removes one factor of a wedge, applies `φ` to it, and lets the result act on the linear form by
`(g l)(s) = l(g s)`; see `LinearMap.exteriorSymmetricDualDifferential_ιMulti_tmul`. -/
def exteriorSymmetricDualDifferential :
    ⋀[A]^(k + 1) F ⊗[A] Dual A (Sym[A]^(i + 1)G) →ₗ[A] ⋀[A]^k F ⊗[A] Dual A (Sym[A]^i G) :=
  (TensorProduct.comm A _ _).toLinearMap ∘ₗ TensorProduct.lift
    ((exteriorPower.generalizedContractLeft k ∘ₗ LinearMap.lcomp A _ φ ∘ₗ
      SymmetricPower.curryLeft i).flip)

/-- The value on `x ⊗ l` is the generalized contraction of `x` along the map
`f ↦ (s ↦ l(φ(f) s))`. -/
theorem exteriorSymmetricDualDifferential_tmul (x : ⋀[A]^(k + 1) F)
    (l : Dual A (Sym[A]^(i + 1)G)) :
    φ.exteriorSymmetricDualDifferential k i (x ⊗ₜ l) =
      TensorProduct.comm A _ _
        (exteriorPower.generalizedContractLeft k (SymmetricPower.curryLeft i l ∘ₗ φ) x) :=
  (rfl)

/-- The differential on a wedge of vectors is an alternating sum of deletions. -/
@[simp]
theorem exteriorSymmetricDualDifferential_ιMulti_tmul (v : Fin (k + 1) → F)
    (l : Dual A (Sym[A]^(i + 1)G)) :
    φ.exteriorSymmetricDualDifferential k i (exteriorPower.ιMulti A (k + 1) v ⊗ₜ l) =
      ∑ j : Fin (k + 1), (-1 : A) ^ (j : ℕ) •
        (exteriorPower.ιMulti A k (j.removeNth v) ⊗ₜ SymmetricPower.curryLeft i l (φ (v j))) := by
  simp [exteriorSymmetricDualDifferential_tmul]

/-- Two consecutive differentials compose to zero: contractions of a wedge anticommute, and the
two elements of `G` that they produce act on linear forms in either order. -/
@[simp]
theorem exteriorSymmetricDualDifferential_comp_self :
    φ.exteriorSymmetricDualDifferential k i ∘ₗ
      φ.exteriorSymmetricDualDifferential (k + 1) (i + 1) = 0 := by
  apply ext_ιMulti_tmul
  intro v l
  simp only [LinearMap.comp_apply, exteriorSymmetricDualDifferential_ιMulti_tmul, map_sum, map_smul,
    LinearMap.zero_apply]
  have h := sum_sum_removeNth_tmul_eq_zero
    (β := (SymmetricPower.curryLeft i ∘ₗ SymmetricPower.curryLeft (i + 1) l ∘ₗ φ).compl₂ φ)
    (fun u w ↦ SymmetricPower.curryLeft_comm i l (φ u) (φ w)) v
  simpa only [LinearMap.compl₂_apply, LinearMap.comp_apply] using h

/-- The differential is natural: covariant in the source of `φ` and contravariant in its
target. -/
theorem exteriorSymmetricDualDifferential_comp_map {φ : F →ₗ[A] G} {φ' : F' →ₗ[A] G'}
    {f : F →ₗ[A] F'} {g : G' →ₗ[A] G} (h : g ∘ₗ φ' ∘ₗ f = φ) :
    φ'.exteriorSymmetricDualDifferential k i ∘ₗ
        TensorProduct.map (exteriorPower.map (k + 1) f) (SymmetricPower.map g).dualMap =
      TensorProduct.map (exteriorPower.map k f) (SymmetricPower.map g).dualMap ∘ₗ
        φ.exteriorSymmetricDualDifferential k i := by
  subst h
  apply ext_ιMulti_tmul
  intro v l
  simp [LinearMap.dualMap_apply', SymmetricPower.curryLeft_comp_map, Fin.removeNth_comp,
    Function.comp_def]

end Strand

/-! ### The Eagon–Northcott differentials -/

section EagonNorthcott

variable (φ : F →ₗ[A] G) (n : ℕ)

/-- The differential of the Eagon–Northcott complex from the term of index `i + 2` to the term of
index `i + 1`. It is `LinearMap.exteriorSymmetricDualDifferential` on the first two factors and the
identity on `(⋀ⁿG)^∨`. -/
def eagonNorthcottTermDifferential (i : ℕ) :
    TauCeti.EagonNorthcottTerm A F G n (i + 1) →ₗ[A] TauCeti.EagonNorthcottTerm A F G n i :=
  (φ.exteriorSymmetricDualDifferential (n + i) i).rTensor _

/-- The value of the differential between two terms on `z ⊗ μ`. -/
@[simp]
theorem eagonNorthcottTermDifferential_tmul (i : ℕ)
    (z : ⋀[A]^(n + i + 1) F ⊗[A] Dual A (Sym[A]^(i + 1)G)) (μ : Dual A (⋀[A]^n G)) :
    φ.eagonNorthcottTermDifferential n i (z ⊗ₜ μ) =
      φ.exteriorSymmetricDualDifferential (n + i) i z ⊗ₜ μ :=
  (rfl)

/-- Two consecutive differentials between terms of positive index compose to zero, for every `φ`. -/
@[simp]
theorem eagonNorthcottTermDifferential_comp_self (i : ℕ) :
    φ.eagonNorthcottTermDifferential n i ∘ₗ φ.eagonNorthcottTermDifferential n (i + 1) = 0 :=
  (LinearMap.rTensor_comp _ _ _).symm.trans <|
    (congrArg _ (φ.exteriorSymmetricDualDifferential_comp_self (n + i) i)).trans
      (LinearMap.rTensor_zero _)

/-- The last map `⋀ⁿF ⊗ (Sym⁰G)^∨ ⊗ (⋀ⁿG)^∨ → A` of the Eagon–Northcott complex. It sends
`x ⊗ l ⊗ μ` to `l(1) μ(⋀ⁿφ(x))`, where `1` is the empty product in `Sym⁰G`. -/
def eagonNorthcottFirstDifferential : TauCeti.EagonNorthcottTerm A F G n 0 →ₗ[A] A :=
  TensorProduct.lift ((LinearMap.lcomp A A (exteriorPower.map n φ)).flip ∘ₗ
    (TensorProduct.rid A _).toLinearMap ∘ₗ
      (Dual.eval A _ (⨂ₛ[A] j : Fin 0, (j.elim0 : G))).lTensor (⋀[A]^n F))

/-- The value of the last map on `x ⊗ l ⊗ μ` is `l(1) μ(⋀ⁿφ(x))`. -/
@[simp]
theorem eagonNorthcottFirstDifferential_tmul (x : ⋀[A]^n F) (l : Dual A (Sym[A]^0G))
    (μ : Dual A (⋀[A]^n G)) :
    φ.eagonNorthcottFirstDifferential n ((x ⊗ₜ l) ⊗ₜ μ) =
      l (⨂ₛ[A] j : Fin 0, (j.elim0 : G)) * μ (exteriorPower.map n φ x) := by
  simp [eagonNorthcottFirstDifferential]

/-- For every `φ`, the composite of the last two maps factors through `⋀ⁿ⁺¹φ`: it contracts
`⋀ⁿ⁺¹φ(x)` with the linear form on `G` given by `l` and evaluates `μ` at the result. -/
private theorem eagonNorthcottFirstDifferential_termDifferential_tmul (x : ⋀[A]^(n + 1) F)
    (l : Dual A (Sym[A]^1G)) (μ : Dual A (⋀[A]^n G)) :
    φ.eagonNorthcottFirstDifferential n
        (φ.eagonNorthcottTermDifferential n 0 ((x ⊗ₜ l) ⊗ₜ μ)) =
      μ (TauCeti.koszulDifferential
        ((SymmetricPower.curryLeft 0 l).flip (⨂ₛ[A] j : Fin 0, (j.elim0 : G))) n
          (exteriorPower.map (n + 1) φ x)) := by
  revert x
  refine LinearMap.congr_fun (f := φ.eagonNorthcottFirstDifferential n ∘ₗ
      φ.eagonNorthcottTermDifferential n 0 ∘ₗ (TensorProduct.mk A _ _).flip μ ∘ₗ
        (TensorProduct.mk A _ _).flip l) (g := μ ∘ₗ TauCeti.koszulDifferential _ n ∘ₗ
          exteriorPower.map (n + 1) φ) (exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
  simp [TauCeti.koszulDifferential_ιMulti, TensorProduct.sum_tmul, TensorProduct.smul_tmul',
    Function.comp_def, mul_assoc, mul_left_comm]

/-- The last two maps of the Eagon–Northcott complex compose to zero if `⋀ⁿ⁺¹G = 0`. -/
@[simp]
theorem eagonNorthcottFirstDifferential_comp_termDifferential [Subsingleton (⋀[A]^(n + 1) G)] :
    φ.eagonNorthcottFirstDifferential n ∘ₗ φ.eagonNorthcottTermDifferential n 0 = 0 := by
  refine TensorProduct.ext_threefold fun x l μ ↦ ?_
  rw [LinearMap.comp_apply, eagonNorthcottFirstDifferential_termDifferential_tmul,
    Subsingleton.elim (exteriorPower.map (n + 1) φ x) 0]
  simp

variable {φ} {φ' : F' →ₗ[A] G'} {f : F →ₗ[A] F'} {g : G' →ₗ[A] G}

/-- The differentials between terms of positive index are natural with respect to pairs
`f : F → F'` and `g : G' → G` with `g ∘ φ' ∘ f = φ`. -/
theorem eagonNorthcottTermDifferential_comp_termMap (h : g ∘ₗ φ' ∘ₗ f = φ) (i : ℕ) :
    φ'.eagonNorthcottTermDifferential n i ∘ₗ TauCeti.EagonNorthcottTerm.map f g n (i + 1) =
      TauCeti.EagonNorthcottTerm.map f g n i ∘ₗ φ.eagonNorthcottTermDifferential n i :=
  TensorProduct.ext' fun z μ ↦ congrArg (· ⊗ₜ[A] (μ ∘ₗ exteriorPower.map n g))
    (LinearMap.congr_fun (exteriorSymmetricDualDifferential_comp_map (n + i) i h) z)

/-- The last map is natural with respect to pairs `f : F → F'` and `g : G' → G` with
`g ∘ φ' ∘ f = φ`. -/
theorem eagonNorthcottFirstDifferential_comp_termMap (h : g ∘ₗ φ' ∘ₗ f = φ) :
    φ'.eagonNorthcottFirstDifferential n ∘ₗ TauCeti.EagonNorthcottTerm.map f g n 0 =
      φ.eagonNorthcottFirstDifferential n := by
  subst h
  refine TensorProduct.ext_threefold fun x l μ ↦ ?_
  refine (φ'.eagonNorthcottFirstDifferential_tmul n (exteriorPower.map n f x)
    (l ∘ₗ SymmetricPower.map g) (μ ∘ₗ exteriorPower.map n g)).trans ?_
  simp only [LinearMap.comp_apply, SymmetricPower.map_tprod, exteriorPower.map_comp,
    eagonNorthcottFirstDifferential_tmul]
  exact congrArg (fun w : Fin 0 → G ↦ l (⨂ₛ[A] j, w j) * μ _) (Subsingleton.elim _ _)

/-- For a pair `f : F → F'` and `g : G' → G` with `g ∘ φ' ∘ f = φ`, the image of the last map of `φ`
lies in that of `φ'`. -/
theorem range_eagonNorthcottFirstDifferential_le (h : g ∘ₗ φ' ∘ₗ f = φ) :
    LinearMap.range (φ.eagonNorthcottFirstDifferential n) ≤
      LinearMap.range (φ'.eagonNorthcottFirstDifferential n) := by
  rw [← eagonNorthcottFirstDifferential_comp_termMap n h]
  exact LinearMap.range_comp_le_range _ _

variable (φ)

/-- The image of the last map is the ideal generated by the values of the linear forms on `⋀ⁿG` at
the elements of the image of `⋀ⁿφ`. -/
theorem range_eagonNorthcottFirstDifferential_eq_span :
    LinearMap.range (φ.eagonNorthcottFirstDifferential n) =
      Ideal.span
        {a | ∃ (μ : Dual A (⋀[A]^n G)) (x : ⋀[A]^n F), μ (exteriorPower.map n φ x) = a} := by
  refine le_antisymm ?_ (Ideal.span_le.2 ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
    | tmul y μ =>
      induction y using TensorProduct.inductionOn with
      | add y w hy hw => rw [TensorProduct.add_tmul, map_add]; exact add_mem hy hw
      | tmul x l =>
        rw [eagonNorthcottFirstDifferential_tmul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨μ, x, rfl⟩)
  · rintro _ ⟨μ, x, rfl⟩
    -- The linear form on `Sym⁰G` that takes the value `1` on the empty product.
    let l : Dual A (Sym[A]^0G) := SymmetricPower.lift
      (MultilinearMap.constOfIsEmpty (RingHom.id A) (fun _ ↦ G) (1 : A)) fun e ↦ by ext; simp
    exact ⟨(x ⊗ₜ l) ⊗ₜ μ, by simp [l]⟩

/-- For projective `G`, the image of the last map is the ideal of `n × n` minors of `φ`. No
finiteness of `G` is needed. -/
theorem range_eagonNorthcottFirstDifferential [Projective A G] :
    LinearMap.range (φ.eagonNorthcottFirstDifferential n) = (LinearMap.range φ).minorsIdeal n := by
  rw [range_eagonNorthcottFirstDifferential_eq_span]
  refine le_antisymm (Ideal.span_le.2 ?_) (Submodule.minorsIdeal_le_iff.2 fun g v hv ↦ ?_)
  · rintro _ ⟨μ, x, rfl⟩
    exact φ.apply_exteriorPower_map_mem_minorsIdeal n μ x
  · choose x hx using hv
    refine Ideal.subset_span ⟨exteriorPower.pairingDual A G n (exteriorPower.ιMulti A n g),
      exteriorPower.ιMulti A n x, ?_⟩
    simp [hx, exteriorPower.pairingDual_ιMulti_ιMulti]

end EagonNorthcott

end LinearMap
