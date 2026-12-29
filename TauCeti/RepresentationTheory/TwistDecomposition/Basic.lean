/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import TauCeti.NumberTheory.WeilNumber.TwistClass.Part
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.Core

import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# The components of a representation attached to twist classes

Let `K` be a field of characteristic zero, `q` a real number and `ρ` a finite-dimensional
representation of a monoid `G` over `K`. Suppose given a family of elements `Φ x ∈ G` with degrees
`d x ≥ 1`. In the motivating example `G` is the fundamental group of a curve over a finite field
with `q` elements, `x` runs through closed points of the curve, `Φ x` is a geometric Frobenius at
`x`, and `d x` is the degree of `x`, so that the residue field at `x` has `q ^ d x` elements. Here
the family is arbitrary. If it is empty, there is no condition and every component defined below is
everything, so some of the results assume it to be nonempty.

A twist class `c` (`TauCeti.TwistClass`), the class of a nonzero number `b` up to Weil `q`-numbers
of integer weight, determines for each `x` the class of `b ^ d x` relative to `q ^ d x`. The
representation `ρ` *has twist class `c`* if for every `x` the characteristic polynomial of
`ρ (Φ x)` splits and all its roots have this class. For instance, the line of a character `χ` with
`χ (Φ x) = b ^ d x` has the class of `b`. If `q > 1` and `K` is algebraically closed, `ρ` has the
class of `χ` exactly when it is the twist by `χ` of a representation on which every `Φ x` is mixed,
that is, has as eigenvalues Weil numbers of integer weights.

The *component* `Representation.twistComponent ρ Φ d c` is the largest subrepresentation of `ρ` of
twist class `c`. We prove that the components are functorial and compatible with tensor products
and twists by characters, and, for a nonempty family, that they are independent and only finitely
many are nonzero. We do not claim that they span in general; see
`Representation.iSup_twistComponent_eq_top` for semisimple representations. When they do span and
the family is nonempty, the resulting decomposition is the only one into subrepresentations of the
given twist classes, and at every single `x` it is the decomposition of the space into the twist
parts of `ρ (Φ x)`.

## Main definitions

* `Representation.HasTwistClass ρ Φ d c`: the representation `ρ` has twist class `c`.
* `Representation.twistComponent ρ Φ d c`: the largest subrepresentation of twist class `c`.

## Main results

* `Representation.IntertwiningMap.hasTwistClass_iff_of_exact`: twist classes in short exact
  sequences.
* `Representation.le_twistComponent_iff`: the universal property of the component.
* `Representation.twistComponent_eq_bot_of_forall_not_hasTwistClass`,
  `Representation.HasTwistClass.twistComponent_eq_bot`: vanishing of the component.
* `Representation.twistComponent_one_eq_top_iff`: for `q > 1`, the component of the trivial class is
  everything exactly when every `ρ (Φ x)` is mixed with split characteristic polynomial.
* `Representation.isMixed_charTwist_inv_twistComponent`: for `q > 1`, the component of the class of a character
  `χ` is the twist by `χ` of a mixed representation.
* `Representation.toSubmodule_twistComponent_charTwist`: the components of the twist by a character.
* `Representation.IntertwiningMap.map_twistComponent_le`: functoriality.
* `Representation.iSupIndep_twistComponent`, `Representation.finite_twistComponent_ne_bot`: for a
  nonempty family, the components are independent and almost all are zero.
* `Representation.eq_twistComponent_of_iSup_eq_top`: uniqueness of the decomposition, for a nonempty
  family.
* `Representation.toSubmodule_twistComponent_eq_twistPart`: if the components span, they are the
  twist parts of each `ρ (Φ x)`.
* `Representation.toSubmodule_twistComponent_tprod`: the components of a tensor product.
* `Representation.toSubmodule_twistComponent_le_iSup_iotaWeightPart`: comparison with `ι`-weights
  modulo `ℤ`.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Corollaire VII.8.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, (5.5).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2.
-/

public section

open Module Polynomial TauCeti TensorProduct

namespace Representation

variable {K G V W U X : Type*} [Field K] [Algebra ℚ K] [Monoid G] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [FiniteDimensional K V]
  [FiniteDimensional K W] [FiniteDimensional K U] {q : ℝ} {ρ : Representation K G V}
  {σ : Representation K G W} {τ : Representation K G U} {Φ : X → G} {d : X → ℕ+}
  {c c' : TwistClass K q}

/-! ### Representations of a given twist class -/

variable (ρ Φ d c) in
/-- The representation `ρ` *has twist class `c`* with respect to the elements `Φ x` of degrees
`d x` if, for every `x`, the characteristic polynomial of `ρ (Φ x)` splits over `K` and all its
roots have the twist class `TwistClass.powHom (d x) c` relative to `q ^ d x`. If `c` is the class
of `b`, this is the class of `b ^ d x`. -/
def HasTwistClass : Prop :=
  ∀ x, (ρ (Φ x)).charpoly.Splits ∧ ∀ α ∈ (ρ (Φ x)).charpoly.roots,
    TauCeti.HasTwistClass (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) α

theorem hasTwistClass_iff :
    ρ.HasTwistClass Φ d c ↔ ∀ x, (ρ (Φ x)).charpoly.Splits ∧ ∀ α ∈ (ρ (Φ x)).charpoly.roots,
      TauCeti.HasTwistClass (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) α :=
  Iff.rfl

/-- The representation `ρ` has twist class `c` exactly when, for every `x`, the twist part of
`ρ (Φ x)` of the class attached to `c` is everything. -/
theorem hasTwistClass_iff_twistPart_eq_top :
    ρ.HasTwistClass Φ d c ↔
      ∀ x, twistPart (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) (ρ (Φ x)) = ⊤ := by
  simp only [hasTwistClass_iff, twistPart_eq_top_iff]

/-- Having twist class `c` depends only on the characteristic polynomials. -/
theorem hasTwistClass_congr (h : ∀ x, (ρ (Φ x)).charpoly = (σ (Φ x)).charpoly) :
    ρ.HasTwistClass Φ d c ↔ σ.HasTwistClass Φ d c := by
  simp only [hasTwistClass_iff, h]

/-- Equivalent representations have the same twist classes. -/
theorem Equiv.hasTwistClass_iff (e : ρ.Equiv σ) :
    ρ.HasTwistClass Φ d c ↔ σ.HasTwistClass Φ d c :=
  hasTwistClass_congr fun x ↦ e.charpoly_apply_eq (Φ x)

/-- A representation on the zero space has every twist class. -/
@[simp]
theorem hasTwistClass_of_subsingleton [Subsingleton V] : ρ.HasTwistClass Φ d c :=
  hasTwistClass_iff_twistPart_eq_top.2 fun _ ↦ Subsingleton.elim _ _

/-- If the characteristic polynomial of each `ρ (Φ x)` is the product of those of `σ (Φ x)` and
`τ (Φ x)`, then `ρ` has twist class `c` exactly when `σ` and `τ` do. -/
theorem hasTwistClass_iff_of_charpoly_eq_mul
    (h : ∀ x, (ρ (Φ x)).charpoly = (σ (Φ x)).charpoly * (τ (Φ x)).charpoly) :
    ρ.HasTwistClass Φ d c ↔ σ.HasTwistClass Φ d c ∧ τ.HasTwistClass Φ d c := by
  have h0 x := (σ (Φ x)).charpoly_monic.ne_zero
  have h0' x := (τ (Φ x)).charpoly_monic.ne_zero
  simp only [hasTwistClass_iff, h, splits_mul (h0 _) (h0' _),
    roots_mul (mul_ne_zero (h0 _) (h0' _)), Multiset.mem_add, or_imp, forall_and]
  tauto

/-- A direct sum has twist class `c` exactly when both summands do. -/
@[simp]
theorem hasTwistClass_prod_iff :
    (σ.prod τ).HasTwistClass Φ d c ↔ σ.HasTwistClass Φ d c ∧ τ.HasTwistClass Φ d c :=
  hasTwistClass_iff_of_charpoly_eq_mul fun x ↦ charpoly_prod_apply σ τ (Φ x)

/-- **Twist classes in short exact sequences.** If `0 → σ → ρ → τ → 0` is an exact sequence of
representations, `ρ` has twist class `c` exactly when `σ` and `τ` do. -/
theorem IntertwiningMap.hasTwistClass_iff_of_exact (i : IntertwiningMap σ ρ)
    (π : IntertwiningMap ρ τ) (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : Function.Exact i π) :
    ρ.HasTwistClass Φ d c ↔ σ.HasTwistClass Φ d c ∧ τ.HasTwistClass Φ d c :=
  hasTwistClass_iff_of_charpoly_eq_mul fun x ↦
    i.charpoly_apply_eq_mul_of_exact π hi hπ hex (Φ x)

/-- A representation has twist class `c` exactly when a given subrepresentation and the quotient by
it do. -/
theorem hasTwistClass_iff_toRepresentation_and_quotient (S : Subrepresentation ρ) :
    ρ.HasTwistClass Φ d c ↔
      S.toRepresentation.HasTwistClass Φ d c ∧ S.quotient.HasTwistClass Φ d c :=
  S.subtype.hasTwistClass_iff_of_exact S.mkQ S.subtype_injective S.mkQ_surjective
    S.exact_subtype_mkQ

/-- A subrepresentation of a representation of twist class `c` has twist class `c`. -/
theorem HasTwistClass.toRepresentation (h : ρ.HasTwistClass Φ d c)
    (S : Subrepresentation ρ) : S.toRepresentation.HasTwistClass Φ d c :=
  ((hasTwistClass_iff_toRepresentation_and_quotient S).1 h).1

/-- A quotient of a representation of twist class `c` has twist class `c`. -/
theorem HasTwistClass.quotient (h : ρ.HasTwistClass Φ d c)
    (S : Subrepresentation ρ) : S.quotient.HasTwistClass Φ d c :=
  ((hasTwistClass_iff_toRepresentation_and_quotient S).1 h).2

/-- For `q > 1`, a representation has the trivial twist class exactly when for every `x` the
characteristic polynomial of `ρ (Φ x)` splits and `ρ (Φ x)` is mixed relative to `q ^ d x`: its
eigenvalues are Weil numbers of integer weights. Over an algebraically closed field the first
condition always holds (`IsAlgClosed.splits`). -/
theorem hasTwistClass_one_iff (hq : 1 < q) :
    ρ.HasTwistClass Φ d (1 : TwistClass K q) ↔
      ∀ x, (ρ (Φ x)).charpoly.Splits ∧ IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) := by
  rw [hasTwistClass_iff_twistPart_eq_top]
  simp only [map_one, twistPart_one_eq_top_iff (one_lt_pow₀ hq (d _).ne_zero)]

/-- For `q > 1`, if `ρ` has the trivial twist class, every `ρ (Φ x)` is mixed relative to
`q ^ d x`: its eigenvalues are Weil numbers of integer weights. -/
theorem HasTwistClass.isMixed (hq : 1 < q) (h : ρ.HasTwistClass Φ d (1 : TwistClass K q)) (x : X) :
    IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) :=
  ((hasTwistClass_one_iff hq).1 h x).2

/-- The tensor product of representations of twist classes `c` and `c'` has twist class
`c * c'`. -/
theorem HasTwistClass.tprod (h : ρ.HasTwistClass Φ d c)
    (h' : σ.HasTwistClass Φ d c') : (ρ.tprod σ).HasTwistClass Φ d (c * c') := by
  rw [hasTwistClass_iff_twistPart_eq_top] at h h' ⊢
  intro x
  have := map₂_mk_twistPart_le (F := ρ (Φ x)) (G := σ (Φ x))
    (c := TwistClass.powHom (d x) c) (c' := TwistClass.powHom (d x) c')
  rw [tprod_apply]
  rwa [h x, h' x, TensorProduct.map₂_mk_top_top_eq_top, top_le_iff, ← map_mul] at this

/-! ### Linear characters and twists -/

section LinearCharacter

variable {χ : G →* Kˣ} {b : Kˣ}

/-- The line on which `G` acts through `χ` has twist class `c` exactly when each `χ (Φ x)` has the
class attached to `c`. -/
theorem hasTwistClass_ofLinearCharacter_iff :
    (ofLinearCharacter χ).HasTwistClass Φ d c ↔
      ∀ x, TauCeti.HasTwistClass (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) (χ (Φ x) : K) := by
  simp [hasTwistClass_iff, charpoly_ofLinearCharacter_apply, Splits.X_sub_C]

/-- If `χ (Φ x) = b ^ d x` for all `x`, as for a character of the Galois group of the finite base
field taking the value `b` at the geometric Frobenius, then the line of `χ` has the twist class
of `b`. -/
theorem hasTwistClass_ofLinearCharacter (hχ : ∀ x, χ (Φ x) = b ^ (d x : ℕ)) :
    (ofLinearCharacter χ).HasTwistClass Φ d (b : TwistClass K q) :=
  hasTwistClass_ofLinearCharacter_iff.2 fun x ↦ by
    rw [hχ x, hasTwistClass_units_iff, TwistClass.powHom_mk]

/-- The line of `χ⁻¹` has the inverse twist class of the line of `χ`. -/
theorem HasTwistClass.ofLinearCharacter_inv (hχ : (ofLinearCharacter χ).HasTwistClass Φ d c) :
    (ofLinearCharacter χ⁻¹).HasTwistClass Φ d c⁻¹ :=
  hasTwistClass_ofLinearCharacter_iff.2 fun x ↦ by
    simpa using (hasTwistClass_ofLinearCharacter_iff.1 hχ x).inv

/-- If the line of `χ` has twist class `c`, twisting a representation by `χ` multiplies its twist
class by `c`. -/
theorem HasTwistClass.charTwist (hχ : (ofLinearCharacter χ).HasTwistClass Φ d c)
    (h : ρ.HasTwistClass Φ d c') : (charTwist χ ρ).HasTwistClass Φ d (c * c') :=
  (tprodEquivCharTwist χ ρ).hasTwistClass_iff.1 (hχ.tprod h)

/-- If the line of `χ` has twist class `c`, the twist of `ρ` by `χ` has class `c * c'` exactly when
`ρ` has class `c'`. -/
theorem hasTwistClass_charTwist_iff (hχ : (ofLinearCharacter χ).HasTwistClass Φ d c) :
    (Representation.charTwist χ ρ).HasTwistClass Φ d (c * c') ↔ ρ.HasTwistClass Φ d c' :=
  ⟨fun h ↦ by simpa using hχ.ofLinearCharacter_inv.charTwist h, hχ.charTwist⟩

/-- Let `q > 1`. If the line of `χ` has twist class `c`, then the twist by `χ` of a representation
`ρ` has twist class `c` exactly when every `ρ (Φ x)` is mixed with split characteristic
polynomial. -/
theorem hasTwistClass_charTwist_iff_forall_splits_and_isMixed (hq : 1 < q)
    (hχ : (ofLinearCharacter χ).HasTwistClass Φ d c) :
    (Representation.charTwist χ ρ).HasTwistClass Φ d c ↔
      ∀ x, (ρ (Φ x)).charpoly.Splits ∧ IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) := by
  rw [← hasTwistClass_one_iff hq, ← hasTwistClass_charTwist_iff (ρ := ρ) hχ, mul_one c]

end LinearCharacter

/-! ### The component of a twist class -/

variable (ρ Φ d c) in
/-- The *component* of `ρ` of twist class `c`: the vectors all of whose translates lie, for every
`x`, in the twist part of `ρ (Φ x)` of the class attached to `c`. It is the largest
subrepresentation of `ρ` of twist class `c` (`Representation.le_twistComponent_iff`). -/
noncomputable def twistComponent : Subrepresentation ρ :=
  Subrepresentation.core ρ
    (⨅ x, twistPart (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) (ρ (Φ x)))

@[simp]
theorem mem_twistComponent {v : V} :
    v ∈ ρ.twistComponent Φ d c ↔ ∀ g x,
      ρ g v ∈ twistPart (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) (ρ (Φ x)) := by
  simp [twistComponent]

/-- The component of class `c` lies in the twist part of each `ρ (Φ x)`. -/
theorem toSubmodule_twistComponent_le (x : X) :
    (ρ.twistComponent Φ d c).toSubmodule ≤
      twistPart (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) (ρ (Φ x)) :=
  Subrepresentation.toSubmodule_core_le.trans (iInf_le _ x)

/-- **The component of class `c` is the largest subrepresentation of twist class `c`.** -/
theorem le_twistComponent_iff {S : Subrepresentation ρ} :
    S ≤ ρ.twistComponent Φ d c ↔ S.toRepresentation.HasTwistClass Φ d c := by
  simp only [twistComponent, Subrepresentation.le_core_iff, le_iInf_iff, hasTwistClass_iff,
    Subrepresentation.toRepresentation_apply]
  exact forall_congr' fun x ↦ le_twistPart_iff fun _ hv ↦ S.apply_mem_toSubmodule _ hv

/-- The component of class `c` has twist class `c`. -/
theorem hasTwistClass_twistComponent :
    (ρ.twistComponent Φ d c).toRepresentation.HasTwistClass Φ d c :=
  le_twistComponent_iff.1 le_rfl

/-- Let `q > 1`, and let `χ` be a character whose line has twist class `c`. The component of class `c` is the twist
by `χ` of a representation, namely its own twist by `χ⁻¹`, on which every `Φ x` is mixed. -/
theorem isMixed_charTwist_inv_twistComponent (hq : 1 < q) {χ : G →* Kˣ}
    (hχ : (ofLinearCharacter χ).HasTwistClass Φ d c) (x : X) :
    IsMixed (q ^ (d x : ℕ))
      (charTwist χ⁻¹ (ρ.twistComponent Φ d c).toRepresentation (Φ x)) := by
  refine HasTwistClass.isMixed hq ?_ x
  simpa using hχ.ofLinearCharacter_inv.charTwist (hasTwistClass_twistComponent (ρ := ρ) (c := c))

/-- If the line of `χ` has twist class `c`, the component of class `c * c'` of the twist of `ρ` by
`χ` is, as a subspace, the component of `ρ` of class `c'`. -/
theorem toSubmodule_twistComponent_charTwist {χ : G →* Kˣ}
    (hχ : (ofLinearCharacter χ).HasTwistClass Φ d c) :
    ((charTwist χ ρ).twistComponent Φ d (c * c')).toSubmodule =
      (ρ.twistComponent Φ d c').toSubmodule := by
  ext v
  simp only [Subrepresentation.mem_toSubmodule, mem_twistComponent, charTwist_apply, map_mul,
    twistPart_smul (hasTwistClass_ofLinearCharacter_iff.1 hχ _), LinearMap.smul_apply,
    Submodule.smul_mem_iff _ (χ _).ne_zero]

/-- The component of class `c` is everything exactly when `ρ` has twist class `c`. -/
@[simp]
theorem twistComponent_eq_top_iff :
    ρ.twistComponent Φ d c = ⊤ ↔ ρ.HasTwistClass Φ d c := by
  rw [twistComponent, Subrepresentation.core_eq_top_iff, iInf_eq_top,
    hasTwistClass_iff_twistPart_eq_top]

/-- For the empty family there is no condition, and all components are everything. -/
@[simp]
theorem twistComponent_of_isEmpty [IsEmpty X] : ρ.twistComponent Φ d c = ⊤ :=
  twistComponent_eq_top_iff.2 (hasTwistClass_iff.2 isEmptyElim)

/-- If at some `x` no eigenvalue of `ρ (Φ x)` has the class attached to `c`, the component of class
`c` is zero. -/
theorem twistComponent_eq_bot_of_forall_not_hasTwistClass (x : X)
    (h : ∀ α ∈ (ρ (Φ x)).charpoly.roots,
      ¬TauCeti.HasTwistClass (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) α) :
    ρ.twistComponent Φ d c = ⊥ := by
  rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_bot,
    ← le_bot_iff, ← twistPart_eq_bot_iff.2 h]
  exact toSubmodule_twistComponent_le x

/-- For a nonempty family, a representation of twist class `c` has zero component at every other
class. -/
theorem HasTwistClass.twistComponent_eq_bot [Nonempty X] (h : ρ.HasTwistClass Φ d c)
    (hne : c' ≠ c) : ρ.twistComponent Φ d c' = ⊥ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact twistComponent_eq_bot_of_forall_not_hasTwistClass x fun α hα hα' ↦
    hne (TwistClass.powHom_injective (d x).ne_zero (hα'.unique ((hasTwistClass_iff.1 h x).2 α hα)))

/-- For a nonempty family, the twist class of a nonzero representation is unique. -/
theorem HasTwistClass.unique [Nontrivial V] [Nonempty X] (h : ρ.HasTwistClass Φ d c)
    (h' : ρ.HasTwistClass Φ d c') : c = c' := by
  by_contra hne
  exact bot_ne_top ((h'.twistComponent_eq_bot hne).symm.trans (twistComponent_eq_top_iff.2 h))

/-- For `q > 1`, the component of the trivial class is the largest subrepresentation on which every
`Φ x` is mixed with split characteristic polynomial, that is, has all its eigenvalues in `K` and
these are Weil numbers of integer weights. -/
theorem le_twistComponent_one_iff (hq : 1 < q) {S : Subrepresentation ρ} :
    S ≤ ρ.twistComponent Φ d (1 : TwistClass K q) ↔
      ∀ x, (S.toRepresentation (Φ x)).charpoly.Splits ∧
        IsMixed (q ^ (d x : ℕ)) (S.toRepresentation (Φ x)) := by
  rw [le_twistComponent_iff, hasTwistClass_one_iff hq]

/-- For `q > 1`, the component of the trivial class is everything exactly when every `ρ (Φ x)` is
mixed with split characteristic polynomial. -/
theorem twistComponent_one_eq_top_iff (hq : 1 < q) :
    ρ.twistComponent Φ d (1 : TwistClass K q) = ⊤ ↔
      ∀ x, (ρ (Φ x)).charpoly.Splits ∧ IsMixed (q ^ (d x : ℕ)) (ρ (Φ x)) := by
  rw [twistComponent_eq_top_iff, hasTwistClass_one_iff hq]

/-- **Functoriality.** An intertwining map carries the component of class `c` into the component of
class `c`. -/
theorem IntertwiningMap.map_twistComponent_le (f : IntertwiningMap ρ σ) :
    (ρ.twistComponent Φ d c).toSubmodule.map f.toLinearMap ≤
      (σ.twistComponent Φ d c).toSubmodule := by
  refine Submodule.map_le_iff_le_comap.2 fun v hv ↦ ?_
  rw [Submodule.mem_comap, IntertwiningMap.toLinearMap_apply, Subrepresentation.mem_toSubmodule]
  exact f.apply_mem_core fun g ↦ (Submodule.mem_iInf _).2 fun x ↦
    f.toLinearMap.map_twistPart_le (f.isIntertwining' (Φ x)).symm
      (Submodule.mem_map_of_mem (mem_twistComponent.1 (Subrepresentation.mem_toSubmodule.1 hv) g x))

/-- **Tensor products.** The tensor product of the components of classes `c` and `c'` lies in the
component of class `c * c'`. -/
theorem map₂_mk_twistComponent_le :
    Submodule.map₂ (TensorProduct.mk K V W) (ρ.twistComponent Φ d c).toSubmodule
        (σ.twistComponent Φ d c').toSubmodule ≤
      ((ρ.tprod σ).twistComponent Φ d (c * c')).toSubmodule := by
  refine Submodule.map₂_le.2 fun v hv w hw ↦ ?_
  rw [Subrepresentation.mem_toSubmodule, mem_twistComponent] at hv hw ⊢
  intro g x
  rw [map_mul, tprod_apply, tprod_apply, TensorProduct.mk_apply, TensorProduct.map_tmul,
    ← TensorProduct.mk_apply]
  exact map₂_mk_twistPart_le (Submodule.apply_mem_map₂ _ (hv g x) (hw g x))

/-- **Comparison with `ι`-weights.** Let `ι` be an embedding of `K` into `ℂ`, and let `β` be the
`ι`-weight of an element `b` of twist class `c`. On the component of class `c`, the `ι`-weights of
each `ρ (Φ x)` relative to `q ^ d x` lie in `β + ℤ`. -/
theorem toSubmodule_twistComponent_le_iSup_iotaWeightPart (ι : K →+* ℂ) {β : ℝ} {b : K}
    (hb : TauCeti.HasTwistClass q c b) (hβ : IsIotaPure ι q β b) (x : X) :
    (ρ.twistComponent Φ d c).toSubmodule ≤
      ⨆ n : ℤ, iotaWeightPart ι (q ^ (d x : ℕ)) (β + n) (ρ (Φ x)) :=
  (toSubmodule_twistComponent_le x).trans <|
    twistPart_le_iSup_iotaWeightPart ι (hb.pow (d x))
      ((isIotaPure_pow_pow_iff (d x).ne_zero).2 hβ)

/-! ### Independence, finiteness and uniqueness -/

/-- For a nonempty family, the components of different twist classes are independent. -/
theorem iSupIndep_twistComponent [Nonempty X] :
    iSupIndep fun c : TwistClass K q ↦ (ρ.twistComponent Φ d c).toSubmodule := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (iSupIndep_twistPart.comp (TwistClass.powHom_injective (d x).ne_zero)).mono
    fun _ ↦ toSubmodule_twistComponent_le x

/-- For a nonempty family, only finitely many twist classes have a nonzero component. -/
theorem finite_twistComponent_ne_bot [Nonempty X] :
    {c : TwistClass K q | ρ.twistComponent Φ d c ≠ ⊥}.Finite := by
  refine (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (iSupIndep_twistComponent (ρ := ρ) (Φ := Φ) (d := d))).subset fun c hc h ↦ hc ?_
  exact Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm)

/-- **Uniqueness of the decomposition.** For a nonempty family, if subrepresentations `S c` of twist
classes `c` span the space, then `S c` is the component of class `c`, for every `c`. -/
theorem eq_twistComponent_of_iSup_eq_top [Nonempty X]
    {S : TwistClass K q → Subrepresentation ρ}
    (hS : ∀ c, (S c).toRepresentation.HasTwistClass Φ d c)
    (htop : ⨆ c, (S c).toSubmodule = ⊤) (c : TwistClass K q) :
    S c = ρ.twistComponent Φ d c :=
  Subrepresentation.toSubmodule_injective <| congrFun
    ((iSupIndep_twistComponent.le_iff_eq_of_iSup_eq_top htop).1
      fun c ↦ Subrepresentation.toSubmodule_le_toSubmodule.2 (le_twistComponent_iff.2 (hS c))) c

/-- **The decomposition is visible at every place.** If the components of `ρ` span the space, then
for each single `x` the component of class `c` is the whole twist part of `ρ (Φ x)` of the class
attached to `c`. -/
theorem toSubmodule_twistComponent_eq_twistPart
    (htop : ⨆ c : TwistClass K q, (ρ.twistComponent Φ d c).toSubmodule = ⊤) (x : X)
    (c : TwistClass K q) :
    (ρ.twistComponent Φ d c).toSubmodule =
      twistPart (q ^ (d x : ℕ)) (TwistClass.powHom (d x) c) (ρ (Φ x)) :=
  congrFun (((iSupIndep_twistPart.comp
    (TwistClass.powHom_injective (d x).ne_zero)).le_iff_eq_of_iSup_eq_top htop).1
      fun _ ↦ toSubmodule_twistComponent_le x) c

open scoped Classical in
/-- For a nonempty family, if the components of `ρ` span the space, the space is their internal
direct sum. -/
theorem isInternal_twistComponent [Nonempty X]
    (htop : ⨆ c : TwistClass K q, (ρ.twistComponent Φ d c).toSubmodule = ⊤) :
    DirectSum.IsInternal fun c : TwistClass K q ↦ (ρ.twistComponent Φ d c).toSubmodule :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_twistComponent htop

/-- **The components of a tensor product.** If the components of `ρ` and those of `σ` span, then
the component of `ρ ⊗ σ` of class `e` is the sum of the tensor products of the components of `ρ` of
class `c` and of `σ` of class `c⁻¹ * e`. -/
theorem toSubmodule_twistComponent_tprod
    (hρ : ⨆ c : TwistClass K q, (ρ.twistComponent Φ d c).toSubmodule = ⊤)
    (hσ : ⨆ c : TwistClass K q, (σ.twistComponent Φ d c).toSubmodule = ⊤) (e : TwistClass K q) :
    ((ρ.tprod σ).twistComponent Φ d e).toSubmodule =
      ⨆ c, Submodule.map₂ (TensorProduct.mk K V W) (ρ.twistComponent Φ d c).toSubmodule
        (σ.twistComponent Φ d (c⁻¹ * e)).toSubmodule := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp only [twistComponent_of_isEmpty, Subrepresentation.toSubmodule_top,
      TensorProduct.map₂_mk_top_top_eq_top, iSup_const]
  refine (congrFun ((iSupIndep_twistComponent.le_iff_eq_of_iSup_eq_top (f := fun e ↦ ⨆ c,
    Submodule.map₂ (TensorProduct.mk K V W) (ρ.twistComponent Φ d c).toSubmodule
      (σ.twistComponent Φ d (c⁻¹ * e)).toSubmodule) ?_).1 fun e ↦ iSup_le fun c ↦ ?_) e).symm
  · rw [iSup_comm, eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← hρ, ← hσ]
    simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
    exact iSup₂_le fun c' c ↦ le_iSup₂_of_le c (c * c') (by rw [inv_mul_cancel_left])
  · simpa using map₂_mk_twistComponent_le (ρ := ρ) (σ := σ) (Φ := Φ) (d := d) (c := c)
      (c' := c⁻¹ * e)

end Representation
