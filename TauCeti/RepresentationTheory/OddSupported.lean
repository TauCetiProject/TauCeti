/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Algebra.Regular.SMul
import TauCeti.Data.Set.Function

/-!
# Odd functions for an involution, and the monomial representation on them

Let `σ` be a map from a type `X` to itself, typically an involution without fixed points, and let
`S` be a set in `X`. A function `f` on `X` with values in a module `M` is *odd* for `σ` when
`f (σ x) = -f x` for every `x`. The odd functions vanishing outside `S` form the submodule
`TauCeti.oddSupported R M σ S` of the functions on `X`.

When `σ` is an involution without fixed points on `S`, the set `S` is a union of pairs
`{x, σ x}`, and an odd function is determined by its value at one point of each pair: the module
has one copy of `M` for each pair, but no preferred point in a pair, so no preferred basis. The
functions `TauCeti.oddSingle σ x m`, with value `m` at `x`, value `-m` at `σ x` and zero
elsewhere when `σ x ≠ x` (the function is zero when `σ x = x`), satisfy
`oddSingle σ (σ x) m = -oddSingle σ x m`, and those at the points of a set `T` of
representatives of the pairs correspond to the standard basis of the functions on `T` under the
restriction isomorphism `TauCeti.oddSupported.restrictEquiv`.

A group acting on `X`, commuting with `σ` and preserving `S`, acts on this module by translation
of functions, `(γ • f) x = f (γ⁻¹ • x)`: the representation `TauCeti.oddSupportedRep`. It carries
`oddSingle σ x m` to `oddSingle σ (γ • x) m`, so it permutes these functions up to sign: it is a
monomial representation, given without choosing a point in each pair. The representation
`TauCeti.signedPermRep` describes a monomial representation by a sign cocycle on a set instead,
which for the pairs `{x, σ x}` requires such a choice.

A function fixed by a translation `γ` vanishes at every point `x` that `γ` carries to `σ x`,
when multiplication by `2` is injective on `M`, since its values at `x` and `σ x` are then both
equal and opposite (`TauCeti.apply_eq_zero_of_oddSupportedRep_apply_eq`). So the functions fixed
by a set of translations are supported on the pairs that none of them swaps: when the
translations fix a point `x₀` and swap every other pair in `S`, the fixed functions are exactly
the functions in `TauCeti.oddSupported R M σ S` of the form `oddSingle σ x₀ m`
(`TauCeti.forall_oddSupportedRep_apply_eq_iff_exists_oddSingle`). Every function
`oddSingle σ x₀ m` is one of them when `σ` is an involution and `x₀` and `σ x₀` are in `S`
(`TauCeti.oddSingle_mem_oddSupported`).

The pairs `{x, σ x}` are often the fibres of a map `f` from `X` to a type `Y`, as for the
quotient of a group by a central subgroup of order two. Then the odd functions supported on the
preimage of a set `B` in the image of `f` are isomorphic to the functions on `B`
(`TauCeti.nonempty_oddSupported_preimage_linearEquiv`), while the preimage has twice as many
elements as `B` (`Set.ncard_preimage_eq_two_mul_ncard`).

## Main definitions

* `TauCeti.oddSupported`: the submodule of the odd functions vanishing outside a set.
* `TauCeti.oddSingle`: the odd function with a prescribed value at a point, supported on the pair
  of that point.
* `TauCeti.oddSupportedRep`: the representation by translation of a group commuting with `σ` and
  preserving the set.
* `TauCeti.oddSupported.restrictEquiv`: restriction to a set of representatives of the pairs.

## Main results

* `TauCeti.sum_oddSingle_smul`: the sum of `oddSingle σ x r y • F y` over `y` is
  `r • F x - r • F (σ x)`.
* `TauCeti.indicator_oddSingle_eq_zero_of_notMem_of_notMem`: the function `oddSingle σ x m`
  vanishes on a set containing neither `x` nor `σ x`.
* `TauCeti.oddSupportedRep_apply_oddSingle`: the group permutes the functions `oddSingle σ x m`.
* `TauCeti.forall_oddSupportedRep_apply_eq_iff_exists_oddSingle`: the functions in
  `TauCeti.oddSupported R M σ S` fixed by translations that fix a point `x₀` and swap every
  other pair are those of the form `oddSingle σ x₀ m`, when multiplication by `2` is injective
  on `M`.
* `TauCeti.nonempty_oddSupported_preimage_linearEquiv`: for a map whose fibres are the pairs
  `{x, σ x}`, the odd functions supported on the preimage of `B` are the functions on `B`.
-/

public section

noncomputable section

open Function

namespace TauCeti

variable {R M X : Type*} [Semiring R] [AddCommGroup M] [Module R M] {σ : X → X} {S : Set X}

section Submodule

variable (R M σ S) in
/-- The submodule of the functions `f : X → M` that are odd for the map `σ : X → X`, that is
`f (σ x) = -f x` for every `x`, and vanish outside the set `S`. -/
def oddSupported : Submodule R (X → M) where
  carrier := {f | (∀ x, f (σ x) = -f x) ∧ ∀ x ∉ S, f x = 0}
  add_mem' {f g} hf hg :=
    ⟨fun x ↦ by simp [hf.1 x, hg.1 x, add_comm], fun x hx ↦ by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ rfl⟩
  smul_mem' r f hf := ⟨fun x ↦ by simp [hf.1 x], fun x hx ↦ by simp [hf.2 x hx]⟩

/-- A function lies in `TauCeti.oddSupported R M σ S` exactly when it changes sign under `σ` and
vanishes outside `S`. -/
theorem mem_oddSupported_iff {f : X → M} :
    f ∈ oddSupported R M σ S ↔ (∀ x, f (σ x) = -f x) ∧ ∀ x ∉ S, f x = 0 :=
  Iff.rfl

/-- A function in `TauCeti.oddSupported R M σ S` changes sign under `σ`. -/
theorem apply_map_of_mem_oddSupported {f : X → M} (hf : f ∈ oddSupported R M σ S) (x : X) :
    f (σ x) = -f x :=
  hf.1 x

/-- A function in `TauCeti.oddSupported R M σ S` vanishes outside `S`. -/
theorem apply_eq_zero_of_mem_oddSupported {f : X → M} (hf : f ∈ oddSupported R M σ S) {x : X}
    (hx : x ∉ S) : f x = 0 :=
  hf.2 x hx

/-- An odd function with the same value at `x` and at `σ x` vanishes at `x`, when multiplication
by `2` is injective on `M`. -/
theorem apply_eq_zero_of_mem_oddSupported_of_apply_map_eq {f : X → M}
    (hf : f ∈ oddSupported R M σ S) (h2 : IsSMulRegular M (2 : R)) {x : X}
    (h : f (σ x) = f x) : f x = 0 :=
  h2.eq_zero_of_eq_neg (h.symm.trans (apply_map_of_mem_oddSupported hf x))

/-- The odd functions vanishing outside a set vanish outside every larger set. -/
theorem oddSupported_mono {S' : Set X} (h : S ⊆ S') :
    oddSupported R M σ S ≤ oddSupported R M σ S' :=
  fun _ hf ↦ mem_oddSupported_iff.mpr ⟨apply_map_of_mem_oddSupported hf,
    fun _ hx ↦ apply_eq_zero_of_mem_oddSupported hf fun hxS ↦ hx (h hxS)⟩

end Submodule

section Single

variable [DecidableEq X]

/-- The difference of the functions with the single value `m` at `x` and at `σ x`. When
`σ x ≠ x` it has value `m` at `x`, value `-m` at `σ x` and zero elsewhere; when `σ x = x` it is
zero. When `σ` is an involution it is odd for `σ` (`TauCeti.oddSingle_mem_oddSupported`). -/
def oddSingle (σ : X → X) (x : X) (m : M) : X → M :=
  Pi.single x m - Pi.single (σ x) m

/-- The function `oddSingle σ x m` is the difference of the functions with the single value `m`
at `x` and at `σ x`. -/
theorem oddSingle_apply (x : X) (m : M) (y : X) :
    oddSingle σ x m y = (Pi.single x m : X → M) y - (Pi.single (σ x) m : X → M) y :=
  (rfl)

/-- The function `oddSingle σ x m` vanishes at every point other than `x` and `σ x`. -/
theorem oddSingle_apply_of_ne_of_ne {x y : X} (hx : y ≠ x) (hσx : y ≠ σ x) (m : M) :
    oddSingle σ x m y = 0 := by
  rw [oddSingle_apply, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hσx, sub_zero]

/-- For an involution `σ`, the function `oddSingle σ (σ x) m` is the negative of
`oddSingle σ x m`. -/
theorem oddSingle_map (hσ : Involutive σ) (x : X) (m : M) :
    oddSingle σ (σ x) m = -oddSingle σ x m := by
  simp [oddSingle, hσ x]

/-- For an involution `σ` and a point `x` of `S` with `σ x` in `S`, the function
`oddSingle σ x m` is odd and vanishes outside `S`. -/
theorem oddSingle_mem_oddSupported (hσ : Involutive σ) {x : X} (hx : x ∈ S) (hσx : σ x ∈ S)
    (m : M) : oddSingle σ x m ∈ oddSupported R M σ S := by
  refine mem_oddSupported_iff.mpr ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [oddSingle_apply, Pi.single_apply, hσ.eq_iff, hσ x, neg_sub]
  · exact oddSingle_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hy).symm
      (ne_of_mem_of_not_mem hσx hy).symm m

/-- At a point `x` that `σ` does not fix, the function `oddSingle σ x m` has the value `m`. -/
@[simp]
theorem oddSingle_apply_self {x : X} (hx : σ x ≠ x) (m : M) : oddSingle σ x m x = m := by
  simp [oddSingle_apply, Pi.single_eq_of_ne hx.symm]

/-- The function `oddSingle σ x m` vanishes on every set that contains neither `x` nor `σ x`:
its restriction to such a set, extended by zero, is zero. -/
theorem indicator_oddSingle_eq_zero_of_notMem_of_notMem {x : X} (hx : x ∉ S) (hσx : σ x ∉ S)
    (m : M) : S.indicator (oddSingle σ x m) = 0 :=
  Set.indicator_eq_zero.mpr <| Set.disjoint_left.mpr fun _ hy hyS ↦ hy <|
    oddSingle_apply_of_ne_of_ne (ne_of_mem_of_not_mem hyS hx) (ne_of_mem_of_not_mem hyS hσx) m

/-- The sum over `y` of `oddSingle σ x r y • F y` is `r • F x - r • F (σ x)`. When `σ x ≠ x`
the function `oddSingle σ x r` has the value `r` at `x` and the value `-r` at `σ x`; when
`σ x = x` the function vanishes, and so do both sides. -/
@[simp]
theorem sum_oddSingle_smul {A N : Type*} [Ring A] [AddCommGroup N] [Module A N] [Fintype X]
    (σ : X → X) (x : X) (r : A) (F : X → N) :
    ∑ y, oddSingle σ x r y • F y = r • F x - r • F (σ x) := by
  simp [oddSingle_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]

end Single

section Representation

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

variable (R M) in
/-- The representation of a group `Γ` on the odd functions vanishing outside `S`, by translation
of functions: `(γ • f) x = f (γ⁻¹ • x)`. The action of `Γ` on `X` has to commute with `σ` and to
preserve `S`. The group permutes the functions `TauCeti.oddSingle σ x m`, so this is a monomial
representation. -/
def oddSupportedRep (hσ : ∀ (γ : Γ) (x : X), γ • σ x = σ (γ • x))
    (hS : ∀ (γ : Γ), ∀ x ∈ S, γ • x ∈ S) : Representation R Γ (oddSupported R M σ S) :=
  ((Representation.trivial R Γ M).funLeft X).subrepresentation (oddSupported R M σ S)
    fun γ f hf ↦ Submodule.mem_comap.mpr <| mem_oddSupported_iff.mpr
      ⟨fun x ↦ by simpa [hσ] using apply_map_of_mem_oddSupported hf (γ⁻¹ • x), fun x hx ↦ by
        simpa using apply_eq_zero_of_mem_oddSupported hf fun h ↦ hx (by simpa using hS γ _ h)⟩

/-- The translation representation on the odd functions: `(γ • f) x = f (γ⁻¹ • x)`. -/
@[simp]
theorem oddSupportedRep_apply (hσ : ∀ (γ : Γ) (x : X), γ • σ x = σ (γ • x))
    (hS : ∀ (γ : Γ), ∀ x ∈ S, γ • x ∈ S) (γ : Γ) (f : oddSupported R M σ S) (x : X) :
    (oddSupportedRep R M hσ hS γ f : X → M) x = (f : X → M) (γ⁻¹ • x) := by
  rw [oddSupportedRep, Representation.subrepresentation_apply]
  simp

/-- **The translation representation on the odd functions is monomial**: the element `γ` carries
the function `oddSingle σ x m` to `oddSingle σ (γ • x) m`. -/
theorem oddSupportedRep_apply_oddSingle [DecidableEq X]
    (hσ : ∀ (γ : Γ) (x : X), γ • σ x = σ (γ • x)) (hS : ∀ (γ : Γ), ∀ x ∈ S, γ • x ∈ S) (γ : Γ)
    {x : X} {m : M} (h : oddSingle σ x m ∈ oddSupported R M σ S) :
    (oddSupportedRep R M hσ hS γ ⟨oddSingle σ x m, h⟩ : X → M) = oddSingle σ (γ • x) m := by
  funext y
  simp [oddSingle_apply, Pi.single_apply, inv_smul_eq_iff, hσ]

/-- **An odd function fixed by a translation vanishes at the points whose pairs it swaps**: if
`γ` fixes the odd function `f` and carries `x` to `σ x`, then `f x = 0`, provided that
multiplication by `2` is injective on `M`. -/
theorem apply_eq_zero_of_oddSupportedRep_apply_eq
    (hσ : ∀ (γ : Γ) (x : X), γ • σ x = σ (γ • x)) (hS : ∀ (γ : Γ), ∀ x ∈ S, γ • x ∈ S)
    (h2 : IsSMulRegular M (2 : R)) {γ : Γ} {f : oddSupported R M σ S}
    (hf : oddSupportedRep R M hσ hS γ f = f) {x : X} (hx : γ • x = σ x) :
    (f : X → M) x = 0 := by
  refine apply_eq_zero_of_mem_oddSupported_of_apply_map_eq f.property h2 ?_
  simpa [← hx] using (congrArg (fun g : oddSupported R M σ S ↦ (g : X → M) (σ x)) hf).symm

/-- **The odd functions fixed by translations that swap every pair but one.** Let `T` be a set of
elements of `Γ` that fix a point `x₀` and such that, for every point `x` of `S` other than `x₀`
and `σ x₀`, some element of `T` carries `x` to `σ x`. Then, when multiplication by `2` is
injective on `M`, a function `f` in `TauCeti.oddSupported R M σ S` is fixed by every element of
`T` exactly when it is of the form `oddSingle σ x₀ m`: the fixed vectors of the monomial
representation are supported on the one pair that is not swapped. Only the functions
`oddSingle σ x₀ m` that are odd and vanish outside `S` occur; all of them do when `σ` is an
involution and `x₀` and `σ x₀` are in `S` (`TauCeti.oddSingle_mem_oddSupported`). -/
theorem forall_oddSupportedRep_apply_eq_iff_exists_oddSingle [DecidableEq X]
    (hσ : ∀ (γ : Γ) (x : X), γ • σ x = σ (γ • x)) (hS : ∀ (γ : Γ), ∀ x ∈ S, γ • x ∈ S)
    (h2 : IsSMulRegular M (2 : R)) {T : Set Γ} {x₀ : X} (hfix : ∀ γ ∈ T, γ • x₀ = x₀)
    (hswap : ∀ x ∈ S, x ≠ x₀ → x ≠ σ x₀ → ∃ γ ∈ T, γ • x = σ x) (f : oddSupported R M σ S) :
    (∀ γ ∈ T, oddSupportedRep R M hσ hS γ f = f) ↔ ∃ m, (f : X → M) = oddSingle σ x₀ m := by
  refine ⟨fun hf ↦ ⟨(f : X → M) x₀, funext fun x ↦ ?_⟩, ?_⟩
  · obtain rfl | hx₀ := eq_or_ne x x₀
    · obtain h | h := eq_or_ne (σ x) x
      · -- At a fixed point of `σ` an odd function vanishes.
        simp [oddSingle_apply, h, apply_eq_zero_of_mem_oddSupported_of_apply_map_eq
          f.property h2 (congrArg (f : X → M) h)]
      · simp [oddSingle_apply, Pi.single_eq_of_ne h.symm]
    · obtain rfl | hσx₀ := eq_or_ne x (σ x₀)
      · simp [oddSingle_apply, Pi.single_eq_of_ne hx₀, apply_map_of_mem_oddSupported f.property]
      · rw [oddSingle_apply_of_ne_of_ne hx₀ hσx₀]
        by_cases hx : x ∈ S
        · obtain ⟨γ, hγ, hγx⟩ := hswap x hx hx₀ hσx₀
          exact apply_eq_zero_of_oddSupportedRep_apply_eq hσ hS h2 (hf γ hγ) hγx
        · exact apply_eq_zero_of_mem_oddSupported f.property hx
  · rintro ⟨m, hm⟩ γ hγ
    obtain ⟨f, hf⟩ := f
    subst hm
    exact Subtype.ext <| by rw [oddSupportedRep_apply_oddSingle, hfix γ hγ]

end Representation

/-! ### Representatives of the pairs -/

/-- The difference of the extension by zero of a function on a set `T` and its composition with
an involution `σ` is odd for `σ`, and vanishes outside every set containing `T` and its image
under `σ`. -/
private theorem extend_sub_extend_map_mem_oddSupported (hσ : Involutive σ) {T : Set X}
    (hT : T ∪ σ '' T ⊆ S) (c : T → M) :
    (fun x ↦ extend Subtype.val c 0 x - extend Subtype.val c 0 (σ x)) ∈ oddSupported R M σ S := by
  refine mem_oddSupported_iff.mpr ⟨fun x ↦ by simp [hσ x], fun x hx ↦ ?_⟩
  have h₁ : x ∉ T := fun h ↦ hx (hT (Or.inl h))
  have h₂ : σ x ∉ T := fun h ↦ hx (hT (Or.inr ⟨σ x, h, hσ x⟩))
  simp [extend_val_apply' h₁, extend_val_apply' h₂]

/-- An odd function vanishing outside the disjoint union of a set `T` and its image under an
involution `σ` is recovered from its restriction to `T`: it is the difference of the extension
by zero of the restriction and its composition with `σ`. -/
private theorem extend_restrict_sub_extend_restrict_map (hσ : Involutive σ) {T : Set X}
    (hd : Disjoint T (σ '' T)) (hT : S ⊆ T ∪ σ '' T) {f : X → M}
    (hf : f ∈ oddSupported R M σ S) (x : X) :
    extend Subtype.val (fun t : T ↦ f t) 0 x - extend Subtype.val (fun t : T ↦ f t) 0 (σ x) =
      f x := by
  by_cases hx : x ∈ T
  · have hσx : σ x ∉ T := fun h ↦ Set.disjoint_left.mp hd hx ⟨σ x, h, hσ x⟩
    simp [extend_val_apply hx, extend_val_apply' hσx]
  · by_cases hσx : σ x ∈ T
    · simp [extend_val_apply' hx, extend_val_apply hσx, apply_map_of_mem_oddSupported hf]
    · have hxS : x ∉ S := fun h ↦ (hT h).elim hx fun ⟨t, ht, htx⟩ ↦ hσx (by rwa [← htx, hσ t])
      simp [extend_val_apply' hx, extend_val_apply' hσx,
        apply_eq_zero_of_mem_oddSupported hf hxS]

namespace oddSupported

variable (R M) in
/-- **Restriction of odd functions to a set of representatives.** For an involution `σ` and a
set `T` meeting each pair `{x, σ x}` in `S` in exactly one point, that is with `S` the disjoint
union of `T` and its image under `σ`, an odd function vanishing outside `S` is determined by its
restriction to `T`, which is arbitrary. -/
def restrictEquiv (hσ : Involutive σ) {T : Set X} (hd : Disjoint T (σ '' T))
    (hT : T ∪ σ '' T = S) : oddSupported R M σ S ≃ₗ[R] (T → M) where
  toFun f t := (f : X → M) t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun x ↦ extend Subtype.val c 0 x - extend Subtype.val c 0 (σ x),
    extend_sub_extend_map_mem_oddSupported hσ hT.subset c⟩
  left_inv f := Subtype.ext <| funext <|
    extend_restrict_sub_extend_restrict_map hσ hd hT.superset f.property
  right_inv c := funext fun t ↦ by
    have h : σ t ∉ T := fun h ↦ Set.disjoint_left.mp hd h ⟨t, t.property, rfl⟩
    simp [extend_val_apply' h]

/-- The restriction isomorphism evaluates an odd function at the points of `T`. -/
@[simp]
theorem restrictEquiv_apply (hσ : Involutive σ) {T : Set X} (hd : Disjoint T (σ '' T))
    (hT : T ∪ σ '' T = S) (f : oddSupported R M σ S) (t : T) :
    restrictEquiv R M hσ hd hT f t = (f : X → M) t :=
  (rfl)

/-- The odd function with a given restriction `c` to a set `T` of representatives of the pairs is
the difference of the extension of `c` by zero and its composition with `σ`. -/
theorem coe_restrictEquiv_symm_apply (hσ : Involutive σ) {T : Set X} (hd : Disjoint T (σ '' T))
    (hT : T ∪ σ '' T = S) (c : T → M) (x : X) :
    ((restrictEquiv R M hσ hd hT).symm c : X → M) x =
      extend Subtype.val c 0 x - extend Subtype.val c 0 (σ x) :=
  (rfl)

/-- Restriction to a set `T` of representatives of the pairs carries the function
`oddSingle σ t m`, for `t` in `T`, to the function on `T` with value `m` at `t` and zero
elsewhere. -/
theorem restrictEquiv_oddSingle [DecidableEq X] (hσ : Involutive σ) {T : Set X}
    (hd : Disjoint T (σ '' T)) (hT : T ∪ σ '' T = S) (t : T) (m : M)
    (h : oddSingle σ (t : X) m ∈ oddSupported R M σ S) :
    restrictEquiv R M hσ hd hT ⟨oddSingle σ t m, h⟩ = Pi.single t m := by
  funext t'
  have ht' : (t' : X) ≠ σ t := fun h' ↦ Set.disjoint_left.mp hd t'.property ⟨t, t.property, h'.symm⟩
  simp [oddSingle_apply, Pi.single_apply, ht', Subtype.ext_iff]

end oddSupported

/-! ### Pairs as the fibres of a map -/

section Fibers

variable {Y : Type*} {f : X → Y} {B : Set Y}

variable (R M) in
/-- **Odd functions on a double cover are functions on the base.** Let the fibres of
`f : X → Y` be the pairs `{x, σ x}`, for a map `σ` without fixed points. Then the functions on
`X` that are odd for `σ` and vanish outside the preimage of a set `B` in the image of `f` are
isomorphic to the functions on `B`, by restriction to a set of representatives of the fibres. -/
theorem nonempty_oddSupported_preimage_linearEquiv (hf : ∀ x y, f x = f y ↔ x = y ∨ x = σ y)
    (hσ : ∀ x, σ x ≠ x) (hB : B ⊆ Set.range f) :
    Nonempty (oddSupported R M σ (f ⁻¹' B) ≃ₗ[R] (B → M)) := by
  obtain ⟨T, hbij, hd, hT⟩ := Set.exists_bijOn_disjoint_image_union_image_eq_preimage hf hσ hB
  exact ⟨(oddSupported.restrictEquiv R M (involutive_of_forall_apply_eq_iff hf hσ) hd hT).trans
    (LinearEquiv.funCongrLeft R M (hbij.equiv f).symm)⟩

end Fibers

end TauCeti
