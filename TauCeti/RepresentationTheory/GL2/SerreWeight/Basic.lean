/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight labels for the Serre weights of `GL₂` of a finite field

Let `𝔽_q` be a finite field with `q = p ^ f` elements, and index its embeddings into a large field
`k` of characteristic `p` by `i ∈ ℤ/f`, so that passing from `i` to `i + 1` composes with Frobenius.
A family of pairs of integers `λ = (aᵢ, bᵢ)`, `i ∈ ℤ/f`, labels the representation
`⨂ᵢ (Sym^{aᵢ - bᵢ} k² ⊗ det^{bᵢ})` of `GL₂(𝔽_q)`, the `i`-th factor being twisted by the `i`-th
embedding, whenever `0 ≤ aᵢ - bᵢ ≤ p - 1` for all `i`. Since `det^p` at `i - 1` is `det` at `i`,
replacing `λ` by `λ + (dᵢ, dᵢ)` with `dᵢ = p cᵢ - cᵢ₋₁` does not change the representation. This
file develops the labels: the weights, their classes modulo these relations, and the invariants of
a class. The representations themselves are not constructed here.

## Main definitions

* `TauCeti.GL2Weight f`: the weights `λ = (aᵢ, bᵢ)`, with the root coordinate `aᵢ - bᵢ`
  (`GL2Weight.rootCoord`), the central coordinate `aᵢ + bᵢ` (`GL2Weight.centralCoord`), the central
  weights `(cᵢ, cᵢ)` (`GL2Weight.central`) and the root lattice `(nᵢ, -nᵢ)` (`GL2Weight.rootLift`).
* `TauCeti.mulSubShift p f`: the endomorphism `c ↦ (p cᵢ - cᵢ₋₁)` of `ℤ^{ℤ/f}`.
* `TauCeti.GL2WeightClass p f`: weights modulo the central weights of `p cᵢ - cᵢ₋₁`.
* `TauCeti.GL2WeightClass.rootCoord`, `TauCeti.GL2WeightClass.centralChar`: the root coordinate of
  a class, and its central coordinate modulo the image of `mulSubShift p f`.
* `TauCeti.GL2WeightClass.IsDeep N`, `TauCeti.GL2WeightClass.IsRegular`: a class is `N`-deep when
  `N < aᵢ - bᵢ + 1 < p - N` for all `i`, and regular when `0 ≤ aᵢ - bᵢ ≤ p - 2` for all `i`.

## Main results

* `TauCeti.mulSubShift_injective`: `mulSubShift p f` is injective for `p ≠ 1`.
* `TauCeti.GL2Weight.toClass_eq_toClass_iff`: when two weights have the same class.
* `TauCeti.GL2WeightClass.IsDeep.two_mul_add_two_le`: `N`-deep classes exist only for
  `2 N + 2 ≤ p`.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra and B. Schraen, *Gelfand–Kirillov dimension and mod `p`
  cohomology for `GL₂`*, Invent. Math. 234 (2023), §§2.1–2.2.
-/

public section

namespace TauCeti

variable {p f : ℕ}

/-! ### The endomorphism `p - π` -/

/-- The endomorphism `p - π` of `ℤ^{ℤ/f}`, where `π` is the cyclic shift `(π c)ᵢ = cᵢ₋₁`: it sends
`c` to `(p cᵢ - cᵢ₋₁)ᵢ`. -/
def mulSubShift (p f : ℕ) : (ZMod f → ℤ) →+ (ZMod f → ℤ) where
  toFun c i := p * c i - c (i - 1)
  map_zero' := by ext; simp
  map_add' c d := by ext; simp only [Pi.add_apply]; ring

@[simp]
theorem mulSubShift_apply (c : ZMod f → ℤ) (i : ZMod f) :
    mulSubShift p f c i = p * c i - c (i - 1) := (rfl)

/-- For `p ≠ 1` the endomorphism `p - π` is injective: a vector `c` in its kernel satisfies
`cᵢ = pⁿ cᵢ₊ₙ` for all `n`, so `cᵢ` is divisible by every power of `p`. -/
theorem mulSubShift_injective (hp : p ≠ 1) : Function.Injective (mulSubShift p f) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ funext fun i ↦ ?_
  have h (i : ZMod f) : c i = p * c (i + 1) := by
    have := congrFun hc (i + 1)
    simp only [mulSubShift_apply, add_sub_cancel_right, Pi.zero_apply] at this
    linarith
  have hpow (n : ℕ) : c i = (p : ℤ) ^ n * c (i + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, h (i + n), pow_succ, mul_assoc, Nat.cast_succ, add_assoc]
  by_contra hne
  have hfin : FiniteMultiplicity (p : ℤ) (c i) := Int.finiteMultiplicity_iff.2 ⟨by simpa, hne⟩
  obtain ⟨n, hn⟩ := hfin
  exact hn ⟨_, hpow (n + 1)⟩

/-! ### Weights -/

/-- The weights `λ = (aᵢ, bᵢ)`, `i ∈ ℤ/f`, of the diagonal torus of `GL₂`, one pair of integers
for each embedding of a finite field of degree `f`. -/
abbrev GL2Weight (f : ℕ) : Type := ZMod f → ℤ × ℤ

namespace GL2Weight

/-- The root coordinate `rᵢ = aᵢ - bᵢ` of a weight. -/
def rootCoord (f : ℕ) : GL2Weight f →+ (ZMod f → ℤ) :=
  (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ).compLeft (ZMod f)

@[simp]
theorem rootCoord_apply (l : GL2Weight f) (i : ZMod f) :
    rootCoord f l i = (l i).1 - (l i).2 := (rfl)

/-- The central coordinate `aᵢ + bᵢ` of a weight. -/
def centralCoord (f : ℕ) : GL2Weight f →+ (ZMod f → ℤ) :=
  (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ).compLeft (ZMod f)

@[simp]
theorem centralCoord_apply (l : GL2Weight f) (i : ZMod f) :
    centralCoord f l i = (l i).1 + (l i).2 := (rfl)

/-- The central weight `(cᵢ, cᵢ)`, which labels a power of the determinant. -/
def central (f : ℕ) : (ZMod f → ℤ) →+ GL2Weight f :=
  ((AddMonoidHom.id ℤ).prod (AddMonoidHom.id ℤ)).compLeft (ZMod f)

@[simp]
theorem central_apply (c : ZMod f → ℤ) (i : ZMod f) : central f c i = (c i, c i) := (rfl)

@[simp]
theorem rootCoord_central (c : ZMod f → ℤ) : rootCoord f (central f c) = 0 := by
  ext
  simp

@[simp]
theorem centralCoord_central (c : ZMod f → ℤ) : centralCoord f (central f c) = c + c := (rfl)

/-- The element `(nᵢ, -nᵢ)` of the root lattice; its root coordinate is `2n`. -/
def rootLift (f : ℕ) : (ZMod f → ℤ) →+ GL2Weight f :=
  ((AddMonoidHom.id ℤ).prod (-AddMonoidHom.id ℤ)).compLeft (ZMod f)

@[simp]
theorem rootLift_apply (n : ZMod f → ℤ) (i : ZMod f) : rootLift f n i = (n i, -n i) := (rfl)

@[simp]
theorem rootCoord_rootLift (n : ZMod f → ℤ) : rootCoord f (rootLift f n) = 2 • n := by
  ext
  simp [two_mul]

@[simp]
theorem centralCoord_rootLift (n : ZMod f → ℤ) : centralCoord f (rootLift f n) = 0 := by
  ext
  simp

/-- The root coordinate of the weight `z` placed at `i`. For `z = (1, 0)` it is the unit vector at
`i`, and for the positive root `z = (1, -1)` it is twice that vector. -/
theorem rootCoord_single (i : ZMod f) (z : ℤ × ℤ) :
    rootCoord f (Pi.single i z) = Pi.single i (z.1 - z.2) :=
  (Pi.single_op (fun _ (z : ℤ × ℤ) ↦ z.1 - z.2) (fun _ ↦ sub_self 0) i z).symm

/-- A weight is determined by its root and central coordinates. -/
theorem eq_of_rootCoord_eq_of_centralCoord_eq {l m : GL2Weight f}
    (hr : rootCoord f l = rootCoord f m) (hc : centralCoord f l = centralCoord f m) : l = m := by
  ext i <;>
  · have h := congrFun hr i
    have h' := congrFun hc i
    simp only [rootCoord_apply, centralCoord_apply] at h h'
    omega

/-- The central weights are those with zero root coordinate. -/
theorem rootCoord_eq_zero_iff {l : GL2Weight f} :
    rootCoord f l = 0 ↔ ∃ c, central f c = l := by
  refine ⟨fun h ↦ ⟨fun i ↦ (l i).1, funext fun i ↦ Prod.ext rfl ?_⟩, ?_⟩
  · simpa [sub_eq_zero] using congrFun h i
  · rintro ⟨c, rfl⟩
    exact rootCoord_central c

/-- The central weights `(dᵢ, dᵢ)` with `d = (p cᵢ - cᵢ₋₁)ᵢ`. They label the trivial power of the
determinant, because the `p`-th power of the determinant in one embedding is the determinant in the
next. -/
def frobeniusCentral (p f : ℕ) : AddSubgroup (GL2Weight f) :=
  ((central f).comp (mulSubShift p f)).range

theorem mem_frobeniusCentral_iff {l : GL2Weight f} :
    l ∈ frobeniusCentral p f ↔ ∃ c, central f (mulSubShift p f c) = l :=
  AddMonoidHom.mem_range

end GL2Weight

/-! ### Classes of weights -/

/-- Weights modulo the central weights of `(p cᵢ - cᵢ₋₁)ᵢ`. The root coordinate `aᵢ - bᵢ` depends
only on the class, and two weights in the same class with `0 ≤ aᵢ - bᵢ ≤ p - 1` for all `i` label
the same representation of `GL₂` of a field with `p ^ f` elements. Classes outside these bounds do
not label a representation. -/
abbrev GL2WeightClass (p f : ℕ) : Type := GL2Weight f ⧸ GL2Weight.frobeniusCentral p f

namespace GL2Weight

/-- The class of a weight modulo the central weights of `(p cᵢ - cᵢ₋₁)ᵢ`. -/
def toClass (p : ℕ) {f : ℕ} : GL2Weight f →+ GL2WeightClass p f :=
  QuotientAddGroup.mk' _

/-- `GL2Weight.toClass` is the quotient homomorphism, so that the general API of quotient groups
applies to it. -/
theorem toClass_def : toClass p = QuotientAddGroup.mk' (frobeniusCentral p f) := (rfl)

theorem toClass_surjective : Function.Surjective (toClass p : GL2Weight f → GL2WeightClass p f) :=
  QuotientAddGroup.mk'_surjective _

/-- Two weights have the same class exactly when they differ by the central weight of some
`(p cᵢ - cᵢ₋₁)ᵢ`. -/
theorem toClass_eq_toClass_iff {l m : GL2Weight f} :
    toClass p l = toClass p m ↔ ∃ c, m = l + central f (mulSubShift p f c) := by
  rw [toClass, QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := mem_frobeniusCentral_iff.1 hz
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, mem_frobeniusCentral_iff.2 ⟨c, rfl⟩, rfl⟩

end GL2Weight

namespace GL2WeightClass

open GL2Weight

/-- A function on weights that is unchanged by adding the central weights of `(p cᵢ - cᵢ₋₁)ᵢ`
descends to classes. -/
def lift {α : Type*} (g : GL2Weight f → α)
    (hg : ∀ l c, g (l + central f (mulSubShift p f c)) = g l) : GL2WeightClass p f → α :=
  Quotient.lift g fun l m h ↦ by
    obtain ⟨c, hc⟩ := mem_frobeniusCentral_iff.1 (QuotientAddGroup.leftRel_apply.1 h)
    rw [← hg l c, hc, add_neg_cancel_left]

@[simp]
theorem lift_toClass {α : Type*} (g : GL2Weight f → α)
    (hg : ∀ l c, g (l + central f (mulSubShift p f c)) = g l) (l : GL2Weight f) :
    lift g hg (toClass p l) = g l := (rfl)

/-- The root coordinate `rᵢ = aᵢ - bᵢ` of a class of weights. -/
def rootCoord (p f : ℕ) : GL2WeightClass p f →+ (ZMod f → ℤ) :=
  QuotientAddGroup.lift _ (GL2Weight.rootCoord f) fun l hl ↦ by
    obtain ⟨c, rfl⟩ := mem_frobeniusCentral_iff.1 hl
    exact rootCoord_central _

@[simp]
theorem rootCoord_toClass (l : GL2Weight f) :
    rootCoord p f (toClass p l) = GL2Weight.rootCoord f l := (rfl)

/-- The central coordinate `aᵢ + bᵢ` of a class of weights, modulo the vectors `(p cᵢ - cᵢ₋₁)ᵢ`.
When `0 ≤ aᵢ - bᵢ ≤ p - 1` for all `i`, the scalar matrix of `z` acts on the representation labelled
by `(aᵢ, bᵢ)` as the product over the embeddings of the `aᵢ + bᵢ`-th powers of the image of `z`, so
this coordinate records the central character of that representation. It is defined for every
class. -/
def centralChar (p f : ℕ) :
    GL2WeightClass p f →+ (ZMod f → ℤ) ⧸ (mulSubShift p f).range :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (centralCoord f)) fun l hl ↦ by
    obtain ⟨c, rfl⟩ := mem_frobeniusCentral_iff.1 hl
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨c + c, by rw [centralCoord_central, map_add]⟩

@[simp]
theorem centralChar_toClass (l : GL2Weight f) :
    centralChar p f (toClass p l) = (centralCoord f l : (ZMod f → ℤ) ⧸ (mulSubShift p f).range) :=
  (rfl)

/-- Two weights have the same central character exactly when their central coordinates differ by
some `(p cᵢ - cᵢ₋₁)ᵢ`. -/
theorem centralChar_toClass_eq_iff {l m : GL2Weight f} :
    centralChar p f (toClass p l) = centralChar p f (toClass p m) ↔
      ∃ c, centralCoord f m = centralCoord f l + mulSubShift p f c := by
  rw [centralChar_toClass, centralChar_toClass, QuotientAddGroup.eq, AddMonoidHom.mem_range]
  exact exists_congr fun _ ↦ eq_neg_add_iff_add_eq.trans eq_comm

/-! ### Depth -/

/-- A class of weights is `N`-deep when `N < rᵢ + 1 < p - N` for every `i`, where `rᵢ = aᵢ - bᵢ`. -/
def IsDeep (N : ℕ) (x : GL2WeightClass p f) : Prop :=
  ∀ i, (N : ℤ) < rootCoord p f x i + 1 ∧ rootCoord p f x i + 1 < p - N

/-- A class of weights is regular when `0 ≤ rᵢ ≤ p - 2` for every `i`, where `rᵢ = aᵢ - bᵢ`. -/
def IsRegular (x : GL2WeightClass p f) : Prop :=
  ∀ i, 0 ≤ rootCoord p f x i ∧ rootCoord p f x i ≤ p - 2

variable {M N : ℕ} {x : GL2WeightClass p f}

theorem isDeep_iff :
    x.IsDeep N ↔ ∀ i, (N : ℤ) ≤ rootCoord p f x i ∧ rootCoord p f x i ≤ p - N - 2 :=
  forall_congr' fun _ ↦ by omega

theorem isRegular_iff :
    x.IsRegular ↔ ∀ i, 0 ≤ rootCoord p f x i ∧ rootCoord p f x i ≤ p - 2 := Iff.rfl

/-- Regular classes are the `0`-deep ones. -/
@[simp]
theorem isDeep_zero_iff : x.IsDeep 0 ↔ x.IsRegular := by
  simp [isDeep_iff, isRegular_iff]

theorem IsDeep.mono (hx : x.IsDeep N) (h : M ≤ N) : x.IsDeep M :=
  fun i ↦ by have := hx i; omega

theorem IsDeep.isRegular (hx : x.IsDeep N) : x.IsRegular :=
  isDeep_zero_iff.1 (hx.mono N.zero_le)

/-- There are `N`-deep classes only when `2 N + 2 ≤ p`. -/
theorem IsDeep.two_mul_add_two_le (hx : x.IsDeep N) : 2 * N + 2 ≤ p := by
  have := hx 0
  omega

/-- Twisting by a power of the determinant does not change the root coordinate. -/
@[simp]
theorem rootCoord_add_central (x : GL2WeightClass p f) (c : ZMod f → ℤ) :
    rootCoord p f (x + toClass p (central f c)) = rootCoord p f x := by
  rw [map_add, rootCoord_toClass, rootCoord_central, add_zero]

/-- Twisting by a power of the determinant does not change the depth. -/
@[simp]
theorem isDeep_add_central_iff {c : ZMod f → ℤ} :
    (x + toClass p (central f c)).IsDeep N ↔ x.IsDeep N := by
  simp only [IsDeep, rootCoord_add_central]

/-- Twisting by a power of the determinant does not change regularity. -/
@[simp]
theorem isRegular_add_central_iff {c : ZMod f → ℤ} :
    (x + toClass p (central f c)).IsRegular ↔ x.IsRegular := by
  simp only [IsRegular, rootCoord_add_central]

end GL2WeightClass

end TauCeti
