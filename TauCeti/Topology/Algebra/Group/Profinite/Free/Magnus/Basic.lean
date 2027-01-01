/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.Algebra.FreeAlgebra.KillCompl
public import TauCeti.Topology.Algebra.FreeAlgebra.TruncatedMagnus
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Operations

/-!
# The profinite Magnus algebra

For a commutative ring `R` and a type `I`, the **Magnus algebra** `TauCeti.MagnusAlgebra R I` is
the inverse limit

`𝒜_R(I) = lim_{S, d} R⟨X_i : i ∈ S⟩ / 𝒥^{d + 1}`

of the truncated Magnus algebras `TauCeti.TruncatedMagnusAlgebra R S d`, over the finite sets
`S ⊆ I` of variables and the truncation degrees `d`. The transition map from `(T, e)` to
`(S, d)`, for `S ⊆ T` and `d ≤ e`, deletes the variables outside `S` and then truncates to degree
`d`. Informally, an element of `𝒜_R(I)` is a noncommutative power series in the variables `X i`,
its part of degree at most `d` in the variables of `S` being its projection to the level
`(S, d)`; it may involve infinitely many variables, as a sum over a family converging to `0`
does. When `R` is a topological ring, `𝒜_R(I)` carries the
inverse-limit topology, each finite level having the topology of a finite free `R`-module, and it
is then a topological ring in which the generators converge to `0` along the cofinite filter.

This is the algebra which receives the completed group algebra of a free pro-`p` group on a basis
converging to `1`, by Lazard's theorem, and which carries the Magnus embedding of the maximal
pro-`p` Galois group of a local field of characteristic `p` [Abrashkin 2010, §1.2].

## Main definitions

* `TauCeti.MagnusAlgebra R I`: the inverse limit of the truncated Magnus algebras.
* `TauCeti.MagnusAlgebra.transition`: the transition maps of the inverse system.
* `TauCeti.MagnusAlgebra.proj`: the projection onto a finite level.
* `TauCeti.MagnusAlgebra.lift`: the universal property of the inverse limit.
* `TauCeti.MagnusAlgebra.X`: the generators.
* `TauCeti.MagnusAlgebra.ofFreeAlgebra`: the inclusion of the noncommutative polynomials.
* `TauCeti.MagnusAlgebra.filtration`: the filtration by word length; `filtration 1` is the
  augmentation ideal `𝒥`, and over a Hausdorff topological ring `filtration n` is the closure of
  its `n`-th power.

## Main results

* `TauCeti.MagnusAlgebra.ext`: an element is determined by its projections.
* `TauCeti.MagnusAlgebra.instIsTopologicalRing`: `𝒜_R(I)` is a topological ring.
* `TauCeti.MagnusAlgebra.tendsto_X_cofinite_nhds_zero`: the generators converge to `0` along the
  cofinite filter.
* `TauCeti.MagnusAlgebra.denseRange_ofFreeAlgebra`: the noncommutative polynomials are dense.
* `TauCeti.MagnusAlgebra.algHom_ext_of_continuous`: a continuous algebra map out of `𝒜_R(I)` to
  a Hausdorff algebra is determined by the images of the generators.
* `TauCeti.MagnusAlgebra.mem_filtration_succ_iff`: `filtration (n + 1)` is the kernel of the
  projections to the levels of degree `n`.
* `TauCeti.MagnusAlgebra.mem_filtration_one_iff`: the augmentation ideal `filtration 1` is the
  kernel of the projection to the level `(∅, 0)`, the constant term.
* `TauCeti.MagnusAlgebra.closure_filtration_one_pow`: over a Hausdorff topological ring,
  `filtration n` is the closure of the `n`-th power of the augmentation ideal.

## References

* V. Abrashkin, *Modified proof of a local analogue of the Grothendieck conjecture*,
  J. Théor. Nombres Bordeaux 22 (2010), 1–50, §1.2.
* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Ch. II, §3.
* H. Koch, *Galois Theory of p-Extensions*, Springer (2002), Ch. 7.
-/

public section

open Filter Topology TauCeti.TruncatedMagnusAlgebra

namespace TauCeti

variable (R : Type*) [CommRing R] (I : Type*)

namespace MagnusAlgebra

/-! ### The inverse system -/

open scoped Classical in
/-- The partial map `T → Option S` deleting the variables outside `S`: it sends `i ∈ T` to
`some i` when `i ∈ S` and to `none` otherwise. -/
noncomputable def restrictVars (S T : Finset I) (i : T) : Option S :=
  if h : (i : I) ∈ S then some ⟨i, h⟩ else none

variable {I} in
theorem restrictVars_of_mem {S T : Finset I} {i : T} (h : (i : I) ∈ S) :
    restrictVars I S T i = some ⟨i, h⟩ := by
  simp [restrictVars, h]

variable {I} in
theorem restrictVars_of_notMem {S T : Finset I} {i : T} (h : (i : I) ∉ S) :
    restrictVars I S T i = none := by
  simp [restrictVars, h]

variable {R I}

/-- The transition map of the inverse system of truncated Magnus algebras, from the level
`k = (T, e)` to the level `j = (S, d)` below it: it deletes the variables outside `S` and then
truncates to degree `d`. -/
noncomputable def transition {j k : Finset I × ℕ} (h : j ≤ k) :
    TruncatedMagnusAlgebra R k.1 k.2 →ₐ[R] TruncatedMagnusAlgebra R j.1 j.2 :=
  (truncate h.2).comp (rename (restrictVars I j.1 k.1))

/-- The transition map sends a generator `ι i` with `i ∈ S` to the generator `ι i`. -/
@[simp]
theorem transition_ι {j k : Finset I × ℕ} (h : j ≤ k) {i : k.1} (hi : (i : I) ∈ j.1) :
    transition (R := R) h (ι R k.1 k.2 i) = ι R j.1 j.2 ⟨i, hi⟩ := by
  simp [transition, restrictVars_of_mem hi]

/-- The transition map sends a generator `ι i` with `i ∉ S` to `0`. -/
@[simp]
theorem transition_ι_of_notMem {j k : Finset I × ℕ} (h : j ≤ k) {i : k.1}
    (hi : (i : I) ∉ j.1) : transition (R := R) h (ι R k.1 k.2 i) = 0 := by
  simp [transition, restrictVars_of_notMem hi]

/-- The transition maps compose. -/
@[simp]
theorem transition_transition {j k l : Finset I × ℕ} (h₁ : j ≤ k) (h₂ : k ≤ l)
    (x : TruncatedMagnusAlgebra R l.1 l.2) :
    transition h₁ (transition h₂ x) = transition (h₁.trans h₂) x := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  by_cases hk : (i : I) ∈ k.1
  · by_cases hj : (i : I) ∈ j.1
    · simp [hk, hj]
    · simp [hk, hj]
  · have hj : (i : I) ∉ j.1 := fun hj ↦ hk (h₁.1 hj)
    simp [hk, hj]

/-- The transition map from a level to itself is the identity. -/
@[simp]
theorem transition_self {j : Finset I × ℕ} (x : TruncatedMagnusAlgebra R j.1 j.2) :
    transition le_rfl x = x := by
  rw [← AlgHom.id_apply (R := R) x]
  congr 1
  exact algHom_ext fun i ↦ by simp [i.property]

/-- Between two levels with the same variables, the transition map is the truncation. -/
theorem transition_eq_truncate {S : Finset I} {d e : ℕ} (h : (S, d) ≤ (S, e))
    (x : TruncatedMagnusAlgebra R S e) : transition h x = truncate h.2 x := by
  have : transition (R := R) h = truncate h.2 := algHom_ext fun i ↦ by
    rw [transition_ι h i.property, truncate_ι]
  rw [this]

/-- The transition maps preserve the word-length filtration. -/
theorem transition_mem_filtration {j k : Finset I × ℕ} (h : j ≤ k) {q : ℕ}
    {x : TruncatedMagnusAlgebra R k.1 k.2} (hx : x ∈ filtration q) :
    transition h x ∈ filtration q :=
  map_mem_filtration _ (fun i ↦ by
    by_cases hi : (i : I) ∈ j.1
    · simpa [hi] using ι_mem_filtration_one _
    · simp [hi]) hx

variable (R I)

/-- The compatible families of elements of the truncated Magnus algebras, the subalgebra of the
product whose type is `TauCeti.MagnusAlgebra R I`. -/
def compatibleFamilies :
    Subalgebra R (∀ j : Finset I × ℕ, TruncatedMagnusAlgebra R j.1 j.2) where
  carrier := {x | ∀ ⦃j k⦄ (h : j ≤ k), transition h (x k) = x j}
  mul_mem' {x y} hx hy j k h := by simp [hx h, hy h]
  add_mem' {x y} hx hy j k h := by simp [hx h, hy h]
  algebraMap_mem' r j k h := by simp

end MagnusAlgebra

/-- The **Magnus algebra** `𝒜_R(I)` on the variables `I`: the inverse limit of the truncated
Magnus algebras `TruncatedMagnusAlgebra R S d` over the finite sets `S ⊆ I` and the degrees `d`,
along the transition maps `TauCeti.MagnusAlgebra.transition`. It is the algebra of noncommutative
power series in the variables `X i`, `i ∈ I`; when `R` is a topological ring it carries the
inverse-limit topology, for which the variables converge to `0`. -/
def MagnusAlgebra : Type _ :=
  MagnusAlgebra.compatibleFamilies R I

namespace MagnusAlgebra

noncomputable instance : Ring (MagnusAlgebra R I) :=
  inferInstanceAs (Ring (compatibleFamilies R I))

noncomputable instance : Algebra R (MagnusAlgebra R I) :=
  inferInstanceAs (Algebra R (compatibleFamilies R I))

noncomputable instance : Inhabited (MagnusAlgebra R I) := ⟨0⟩

/-- The projection of the Magnus algebra onto the truncated Magnus algebra at the level
`j = (S, d)`. -/
noncomputable def proj (j : Finset I × ℕ) :
    MagnusAlgebra R I →ₐ[R] TruncatedMagnusAlgebra R j.1 j.2 :=
  (Pi.evalAlgHom R _ j).comp (compatibleFamilies R I).val

variable {R I}

/-- The projections are compatible with the transition maps. -/
@[simp]
theorem transition_proj {j k : Finset I × ℕ} (h : j ≤ k) (x : MagnusAlgebra R I) :
    transition h (proj R I k x) = proj R I j x :=
  (x : compatibleFamilies R I).property h

/-- An element of the Magnus algebra is determined by its projections to the finite levels. -/
@[ext]
theorem ext {x y : MagnusAlgebra R I} (h : ∀ j, proj R I j x = proj R I j y) : x = y :=
  Subtype.ext (funext h)

/-- An element of the Magnus algebra is determined by its projections to the levels above any
given level. -/
theorem ext_of_le {x y : MagnusAlgebra R I} (j₀ : Finset I × ℕ)
    (h : ∀ j, j₀ ≤ j → proj R I j x = proj R I j y) : x = y := by
  classical
  refine ext fun j ↦ ?_
  have hj : j ≤ j ⊔ j₀ := le_sup_left
  rw [← transition_proj hj, ← transition_proj hj, h _ le_sup_right]

/-- The element of the Magnus algebra given by a compatible family. -/
noncomputable def mk (x : ∀ j : Finset I × ℕ, TruncatedMagnusAlgebra R j.1 j.2)
    (hx : ∀ ⦃j k⦄ (h : j ≤ k), transition h (x k) = x j) : MagnusAlgebra R I :=
  ⟨x, hx⟩

@[simp]
theorem proj_mk (x : ∀ j : Finset I × ℕ, TruncatedMagnusAlgebra R j.1 j.2)
    (hx : ∀ ⦃j k⦄ (h : j ≤ k), transition h (x k) = x j) (j : Finset I × ℕ) :
    proj R I j (mk x hx) = x j :=
  (rfl)

section Lift

variable {A : Type*} [Semiring A] [Algebra R A]

/-- **The universal property of the inverse limit.** A family of algebra maps to the truncated
Magnus algebras compatible with the transition maps induces an algebra map to the Magnus
algebra. -/
noncomputable def lift (f : ∀ j : Finset I × ℕ, A →ₐ[R] TruncatedMagnusAlgebra R j.1 j.2)
    (hf : ∀ ⦃j k⦄ (h : j ≤ k) (a : A), transition h (f k a) = f j a) :
    A →ₐ[R] MagnusAlgebra R I :=
  (AlgHom.pi f).codRestrict (compatibleFamilies R I) fun a _ _ h ↦ hf h a

@[simp]
theorem proj_lift (f : ∀ j : Finset I × ℕ, A →ₐ[R] TruncatedMagnusAlgebra R j.1 j.2)
    (hf : ∀ ⦃j k⦄ (h : j ≤ k) (a : A), transition h (f k a) = f j a) (j : Finset I × ℕ)
    (a : A) : proj R I j (lift f hf a) = f j a :=
  (rfl)

/-- Algebra maps to the Magnus algebra agreeing after every projection are equal. -/
theorem algHom_ext_proj {φ ψ : A →ₐ[R] MagnusAlgebra R I}
    (h : ∀ j, (proj R I j).comp φ = (proj R I j).comp ψ) : φ = ψ :=
  AlgHom.ext fun a ↦ ext fun j ↦ AlgHom.congr_fun (h j) a

end Lift

/-! ### The generators -/

variable (R) in
open scoped Classical in
/-- The generator `X i` of the Magnus algebra: its projection to a level `(S, d)` is the generator
`ι i` when `i ∈ S`, and `0` otherwise. -/
noncomputable def X (i : I) : MagnusAlgebra R I :=
  mk (fun j ↦ if h : i ∈ j.1 then ι R j.1 j.2 ⟨i, h⟩ else 0) fun j k h ↦ by
    by_cases hk : i ∈ k.1
    · by_cases hj : i ∈ j.1
      · simp [hk, hj]
      · simp [hk, hj]
    · have hj : i ∉ j.1 := fun hj ↦ hk (h.1 hj)
      simp [hk, hj]

@[simp]
theorem proj_X {j : Finset I × ℕ} {i : I} (h : i ∈ j.1) :
    proj R I j (X R i) = ι R j.1 j.2 ⟨i, h⟩ := by
  simp [X, h]

@[simp]
theorem proj_X_of_notMem {j : Finset I × ℕ} {i : I} (h : i ∉ j.1) :
    proj R I j (X R i) = 0 := by
  simp [X, h]

variable (R I) in
/-- The inclusion of the noncommutative polynomials `R⟨X_i : i ∈ I⟩` into the Magnus algebra,
sending the variable `i` to the generator `X i`. -/
noncomputable def ofFreeAlgebra : FreeAlgebra R I →ₐ[R] MagnusAlgebra R I :=
  FreeAlgebra.lift R (X R)

@[simp]
theorem ofFreeAlgebra_ι (i : I) : ofFreeAlgebra R I (FreeAlgebra.ι R i) = X R i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The projection to a level `(S, d)` of the image of a noncommutative polynomial is the class in
the truncated Magnus algebra of the polynomial with the variables outside `S` deleted. -/
@[simp]
theorem proj_ofFreeAlgebra (j : Finset I × ℕ) (p : FreeAlgebra R I) :
    proj R I j (ofFreeAlgebra R I p) =
      TruncatedMagnusAlgebra.mk R j.1 j.2 (FreeAlgebra.killCompl Subtype.val_injective p) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine FreeAlgebra.hom_ext (funext fun i ↦ ?_)
  by_cases hi : i ∈ j.1
  · simpa [proj_X hi] using (congrArg (TruncatedMagnusAlgebra.mk R j.1 j.2)
      (FreeAlgebra.killCompl_ι (R := R) Subtype.val_injective ⟨i, hi⟩)).symm
  · simp [proj_X_of_notMem hi, FreeAlgebra.killCompl_ι_eq_zero (R := R) Subtype.val_injective
      (l := i) fun s hs ↦ hi (hs ▸ s.property)]

/-- The projection to a level `(S, d)` of the image of a noncommutative polynomial in the
variables `S` is its class in the truncated Magnus algebra. -/
theorem proj_ofFreeAlgebra_lift_val (j : Finset I × ℕ) (p : FreeAlgebra R j.1) :
    proj R I j (ofFreeAlgebra R I (FreeAlgebra.lift R (fun s : j.1 ↦ FreeAlgebra.ι R (s : I)) p)) =
      TruncatedMagnusAlgebra.mk R j.1 j.2 p := by
  rw [proj_ofFreeAlgebra]
  exact congrArg _ (FreeAlgebra.killCompl_lift_ι_comp Subtype.val_injective p)

/-- Every element of a finite level is the projection of a noncommutative polynomial. -/
theorem exists_proj_ofFreeAlgebra_eq (j : Finset I × ℕ) (y : TruncatedMagnusAlgebra R j.1 j.2) :
    ∃ p : FreeAlgebra R I, proj R I j (ofFreeAlgebra R I p) = y := by
  obtain ⟨p, rfl⟩ := TruncatedMagnusAlgebra.mk_surjective y
  exact ⟨_, proj_ofFreeAlgebra_lift_val j p⟩

/-- Every projection is surjective. -/
theorem proj_surjective (j : Finset I × ℕ) : Function.Surjective (proj R I j) := fun y ↦
  let ⟨_, hp⟩ := exists_proj_ofFreeAlgebra_eq j y; ⟨_, hp⟩

/-! ### The topology -/

section Topology

variable [TopologicalSpace R]

/-- The inverse-limit topology on the Magnus algebra, induced from the product of the finite
levels. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (MagnusAlgebra R I) :=
  inferInstanceAs (TopologicalSpace (compatibleFamilies R I))

/-- The Magnus algebra carries the topology induced by its projections to the finite levels. -/
theorem isInducing_proj :
    Topology.IsInducing fun (x : MagnusAlgebra R I) (j : Finset I × ℕ) ↦ proj R I j x :=
  Topology.IsInducing.subtypeVal

/-- The projections of the Magnus algebra to the finite levels are continuous. -/
@[fun_prop]
theorem continuous_proj (j : Finset I × ℕ) : Continuous (proj R I j) :=
  (continuous_apply j).comp isInducing_proj.continuous

/-- A map to the Magnus algebra is continuous iff all its projections are. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → MagnusAlgebra R I} :
    Continuous f ↔ ∀ j, Continuous fun y ↦ proj R I j (f y) :=
  isInducing_proj.continuous_iff.trans continuous_pi_iff

/-- Convergence in the Magnus algebra is convergence of all the projections. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → MagnusAlgebra R I}
    {x : MagnusAlgebra R I} :
    Tendsto f l (𝓝 x) ↔ ∀ j, Tendsto (fun a ↦ proj R I j (f a)) l (𝓝 (proj R I j x)) :=
  isInducing_proj.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A family of elements indexed by the levels, whose member at each level `j` has the same
projection to `j` as `x`, converges to `x`. -/
theorem tendsto_atTop_of_proj_eq {x : MagnusAlgebra R I} {y : Finset I × ℕ → MagnusAlgebra R I}
    (hy : ∀ j, proj R I j (y j) = proj R I j x) : Tendsto y atTop (𝓝 x) :=
  tendsto_nhds_iff.2 fun j ↦ tendsto_nhds_of_eventually_eq <|
    (eventually_ge_atTop j).mono fun k hk ↦ by rw [← transition_proj hk, hy k, transition_proj]

/-- **The generators converge to `0`** along the cofinite filter. -/
theorem tendsto_X_cofinite_nhds_zero : Tendsto (X R : I → MagnusAlgebra R I) cofinite (𝓝 0) :=
  tendsto_nhds_iff.2 fun j ↦ tendsto_nhds_of_eventually_eq <|
    j.1.eventually_cofinite_notMem.mono fun _ hi ↦ by rw [proj_X_of_notMem hi, map_zero]

/-- **The noncommutative polynomials are dense** in the Magnus algebra. -/
theorem denseRange_ofFreeAlgebra : DenseRange (ofFreeAlgebra R I) := fun x ↦ by
  classical
  choose p hp using fun j ↦ exists_proj_ofFreeAlgebra_eq j (proj R I j x)
  exact mem_closure_of_tendsto (tendsto_atTop_of_proj_eq hp) (.of_forall fun j ↦ ⟨p j, rfl⟩)

/-- Continuous algebra maps out of the Magnus algebra to a Hausdorff algebra which agree on the
generators are equal. -/
theorem algHom_ext_of_continuous {B : Type*} [Semiring B] [Algebra R B] [TopologicalSpace B]
    [T2Space B] {f g : MagnusAlgebra R I →ₐ[R] B} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, f (X R i) = g (X R i)) : f = g := by
  have hfg : f.comp (ofFreeAlgebra R I) = g.comp (ofFreeAlgebra R I) :=
    FreeAlgebra.hom_ext (funext fun i ↦ by simpa using h i)
  exact DFunLike.coe_injective <|
    denseRange_ofFreeAlgebra.equalizer hf hg (congrArg DFunLike.coe hfg)

variable (R I)

/-- The Magnus algebra over a topological ring is a topological ring. -/
instance instIsTopologicalRing [IsTopologicalRing R] : IsTopologicalRing (MagnusAlgebra R I) :=
  inferInstanceAs (IsTopologicalRing (compatibleFamilies R I).toSubring)

/-- Scalar multiplication by the topological ring `R` on the Magnus algebra is continuous. -/
instance : ContinuousSMul R (MagnusAlgebra R I) :=
  inferInstanceAs (ContinuousSMul R (compatibleFamilies R I))

/-- The Magnus algebra over a Hausdorff topological ring is Hausdorff. -/
instance [IsTopologicalSemiring R] [T2Space R] : T2Space (MagnusAlgebra R I) :=
  inferInstanceAs (T2Space (compatibleFamilies R I))

end Topology

/-! ### The filtration by word length -/

section Filtration

variable (R I) in
/-- The `n`-th step of the filtration of the Magnus algebra by word length: the ideal of the power
series all of whose monomials have degree at least `n`, that is, whose projections to every finite
level lie in the `n`-th step of its word-length filtration. The ideal `filtration 1` is the
augmentation ideal `𝒥`, and over a Hausdorff topological ring `filtration n` is the closure of its
`n`-th power (`TauCeti.MagnusAlgebra.closure_filtration_one_pow`). -/
noncomputable def filtration (n : ℕ) : Ideal (MagnusAlgebra R I) :=
  ⨅ j : Finset I × ℕ,
    (TruncatedMagnusAlgebra.filtration (R := R) (X := j.1) (d := j.2) n).comap (proj R I j)

theorem mem_filtration_iff {n : ℕ} {x : MagnusAlgebra R I} :
    x ∈ filtration R I n ↔ ∀ j, proj R I j x ∈ TruncatedMagnusAlgebra.filtration n := by
  simp [filtration]

@[simp]
theorem filtration_zero : filtration R I 0 = ⊤ :=
  eq_top_iff.2 fun x _ ↦ mem_filtration_iff.2 fun j ↦ by simp

/-- The word-length filtration is decreasing. -/
theorem filtration_antitone : Antitone (filtration R I) := fun _ _ h _ hx ↦
  mem_filtration_iff.2 fun j ↦ TruncatedMagnusAlgebra.filtration_antitone h
    (mem_filtration_iff.1 hx j)

/-- The word-length filtration is multiplicative. -/
theorem mul_mem_filtration {m n : ℕ} {x y : MagnusAlgebra R I} (hx : x ∈ filtration R I m)
    (hy : y ∈ filtration R I n) : x * y ∈ filtration R I (m + n) :=
  mem_filtration_iff.2 fun j ↦ by
    rw [map_mul]
    exact TruncatedMagnusAlgebra.mul_mem_filtration (mem_filtration_iff.1 hx j)
      (mem_filtration_iff.1 hy j)

instance (n : ℕ) : (filtration R I n).IsTwoSided where
  mul_mem_of_left b hx := by
    simpa using mul_mem_filtration (n := 0) hx (by simp)

/-- The generators lie in the augmentation ideal `filtration 1`. -/
theorem X_mem_filtration_one (i : I) : X R i ∈ filtration R I 1 :=
  mem_filtration_iff.2 fun j ↦ by
    by_cases hi : i ∈ j.1
    · rw [proj_X hi]
      exact ι_mem_filtration_one _
    · rw [proj_X_of_notMem hi]
      exact zero_mem _

/-- The `n`-th power of the augmentation ideal lies in `filtration n`. -/
theorem filtration_one_pow_le (n : ℕ) : filtration R I 1 ^ n ≤ filtration R I n := fun _ hx ↦
  mem_filtration_iff.2 fun j ↦ by
    rw [filtration_eq_pow]
    exact Ideal.pow_le_comap_pow_of_le_comap (proj R I j)
      (fun _ hy ↦ mem_filtration_iff.1 hy j) n hx

/-- An element lies in `filtration (n + 1)` iff its projections to all the levels of degree `n`
vanish. -/
theorem mem_filtration_succ_iff {n : ℕ} {x : MagnusAlgebra R I} :
    x ∈ filtration R I (n + 1) ↔ ∀ S : Finset I, proj R I (S, n) x = 0 := by
  refine ⟨fun hx S ↦ ?_, fun hx ↦ mem_filtration_iff.2 fun j ↦ ?_⟩
  · simpa [filtration_eq_bot (Nat.lt_succ_self n)] using mem_filtration_iff.1 hx (S, n)
  · have hjk : j ≤ (j.1, max j.2 n) := ⟨le_rfl, le_max_left _ _⟩
    have hnk : (j.1, n) ≤ (j.1, max j.2 n) := ⟨le_rfl, le_max_right _ _⟩
    have hk : proj R I (j.1, max j.2 n) x ∈ TruncatedMagnusAlgebra.filtration (n + 1) := by
      rw [← ker_truncate hnk.2, RingHom.mem_ker, AlgHom.coe_toRingHom,
        ← transition_eq_truncate hnk, transition_proj, hx]
    rw [← transition_proj hjk]
    exact transition_mem_filtration hjk hk

/-- **The augmentation ideal is the kernel of the constant term**: an element lies in
`filtration 1` iff its projection to the level `(∅, 0)`, a copy of `R`, vanishes. -/
theorem mem_filtration_one_iff {x : MagnusAlgebra R I} :
    x ∈ filtration R I 1 ↔ proj R I (∅, 0) x = 0 := by
  refine ⟨fun hx ↦ mem_filtration_succ_iff.1 hx ∅, fun hx ↦ mem_filtration_succ_iff.2 fun S ↦ ?_⟩
  -- at degree `0`, every element is a scalar
  have hsurj (y : TruncatedMagnusAlgebra R S 0) : ∃ r, algebraMap R _ r = y := by
    obtain ⟨p, rfl⟩ := TruncatedMagnusAlgebra.mk_surjective y
    induction p using FreeAlgebra.induction with
    | grade0 r => exact ⟨r, ((TruncatedMagnusAlgebra.mk R S 0).commutes r).symm⟩
    | grade1 i =>
      refine ⟨0, ?_⟩
      rw [map_zero, mk_ι]
      simpa using (list_prod_map_ι_eq_zero (R := R) (d := 0) (l := [i]) (by simp)).symm
    | mul a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r * s, by rw [map_mul, map_mul, hr, hs]⟩
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r + s, by rw [map_add, map_add, hr, hs]⟩
  obtain ⟨r, hr⟩ := hsurj (proj R I (S, 0) x)
  have h0 : r • basisWords R (∅ : Finset I) 0 ⟨1, le_rfl⟩ = 0 := by
    have hle : ((∅ : Finset I), 0) ≤ (S, 0) := ⟨Finset.empty_subset _, le_rfl⟩
    rw [← hx, ← transition_proj hle, ← hr, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      basisWords_apply]
    simp
  have hr0 : r = 0 := by
    simpa [-basisWords_apply] using
      congrArg (fun y ↦ (basisWords R (∅ : Finset I) 0).repr y ⟨1, le_rfl⟩) h0
  rw [← hr, hr0, map_zero]

/-- The noncommutative polynomials all of whose monomials have degree at least `n` map into the
`n`-th power of the augmentation ideal. -/
theorem ofFreeAlgebra_mem_filtration_one_pow {n : ℕ} {p : FreeAlgebra R I}
    (hp : p ∈ FreeAlgebra.wordLengthIdeal R I n) :
    ofFreeAlgebra R I p ∈ filtration R I 1 ^ n := by
  refine (FreeAlgebra.wordLengthIdeal_le_iff.2 fun l hl ↦ ?_ : FreeAlgebra.wordLengthIdeal R I n ≤
    (filtration R I 1 ^ n).comap (ofFreeAlgebra R I)) hp
  rw [Ideal.mem_comap, ← hl]
  simpa [map_list_prod, Function.comp_def] using
    Ideal.list_prod_mem_pow (l := l.map (X R)) (by simp [X_mem_filtration_one])

variable [TopologicalSpace R] [IsTopologicalSemiring R] [T2Space R]

/-- Over a Hausdorff topological ring, the steps of the word-length filtration are closed. -/
theorem isClosed_filtration (n : ℕ) : IsClosed (filtration R I n : Set (MagnusAlgebra R I)) := by
  cases n with
  | zero => simp
  | succ n =>
    have : (filtration R I (n + 1) : Set (MagnusAlgebra R I)) =
        ⋂ S : Finset I, proj R I (S, n) ⁻¹' {0} := by
      ext x
      simp [mem_filtration_succ_iff]
    rw [this]
    exact isClosed_iInter fun S ↦ isClosed_singleton.preimage (continuous_proj _)

/-- **The closed powers of the augmentation ideal.** Over a Hausdorff topological ring,
`filtration n` is the closure of the `n`-th power of the augmentation ideal `filtration 1`. -/
theorem closure_filtration_one_pow (n : ℕ) :
    closure ((filtration R I 1 ^ n : Ideal (MagnusAlgebra R I)) : Set (MagnusAlgebra R I)) =
      filtration R I n := by
  refine subset_antisymm (closure_minimal (filtration_one_pow_le n) (isClosed_filtration n))
    fun x hx ↦ ?_
  classical
  have h (j : Finset I × ℕ) : ∃ p : FreeAlgebra R j.1, p ∈ FreeAlgebra.wordLengthIdeal R j.1 n ∧
      TruncatedMagnusAlgebra.mk R j.1 j.2 p = proj R I j x :=
    mem_filtration_iff_exists.1 (mem_filtration_iff.1 hx j)
  choose p hp hpx using h
  refine mem_closure_of_tendsto (tendsto_atTop_of_proj_eq (y := fun j ↦ ofFreeAlgebra R I
    (FreeAlgebra.lift R (fun s : j.1 ↦ FreeAlgebra.ι R (s : I)) (p j))) fun j ↦ ?_)
    (.of_forall fun j ↦ ofFreeAlgebra_mem_filtration_one_pow ?_)
  · rw [proj_ofFreeAlgebra_lift_val, hpx]
  · -- renaming the variables of a level along the inclusion preserves the word length
    refine (FreeAlgebra.wordLengthIdeal_le_iff.2 fun l hl ↦ ?_ :
      FreeAlgebra.wordLengthIdeal R j.1 n ≤ (FreeAlgebra.wordLengthIdeal R I n).comap
        (FreeAlgebra.lift R fun s : j.1 ↦ FreeAlgebra.ι R (s : I))) (hp j)
    rw [Ideal.mem_comap, map_list_prod, List.map_map]
    simpa [Function.comp_def] using FreeAlgebra.list_prod_map_ι_mem_wordLengthIdeal R
      (l := l.map Subtype.val) (by simp [hl])

end Filtration

end MagnusAlgebra

end TauCeti
