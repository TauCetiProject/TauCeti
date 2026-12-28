/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Compressing central endomorphisms along a retraction

Let `p : ρ → σ` be an intertwining map of representations with a section `s : σ → ρ`, that is
`p ∘ s = 1`, so that `σ` is a retract of `ρ`. A central element `c` of the algebra `End_G(ρ)` of
intertwining endomorphisms of `ρ` compresses to `p ∘ c ∘ s`, which is central in `End_G(σ)`. This
compression is an `A`-algebra homomorphism `Z(End_G(ρ)) → Z(End_G(σ))`
(`Representation.IntertwiningMap.centerCompress`).

The compression `d` of `c` is characterized by `d ∘ p = p ∘ c`
(`Representation.IntertwiningMap.centerCompress_eq_iff`), so it does not depend on the section.
More generally `d` and `c` are intertwined by every intertwining map between `ρ` and `σ`, in either
direction (`Representation.IntertwiningMap.centerCompress_comp` and
`Representation.IntertwiningMap.comp_centerCompress`): every map `χ : ρ → σ` factors as
`p ∘ (s ∘ χ)` through the endomorphism `s ∘ χ` of `ρ`, which commutes with `c`.

For the permutation representations `A[G ⧸ K']` and `A[G ⧸ K]` of a group `G` and subgroups
`K' ≤ K` of finite index invertible in `A`, the projection on cosets with the normalized transfer
as its section makes `A[G ⧸ K]` a retract of `A[G ⧸ K']`. The compression is then the transition
map between the centres of the Hecke algebras `End_G(A[G ⧸ K'])` and `End_G(A[G ⧸ K])` along which
the Bernstein centre of a locally profinite group is the inverse limit.

## Main definitions

* `Representation.IntertwiningMap.centerCompress p s h`: for `h : p ∘ s = 1`, the `A`-algebra
  homomorphism `c ↦ p ∘ c ∘ s` from the centre of `End_G(ρ)` to the centre of `End_G(σ)`.

## Main results

* `Representation.IntertwiningMap.centerCompress_comp`,
  `Representation.IntertwiningMap.comp_centerCompress`: intertwining maps `ρ → σ` and `σ → ρ`
  intertwine a central element with its compression.
* `Representation.IntertwiningMap.centerCompress_eq_iff`: the compression of `c` is the central
  element `d` with `d ∘ p = p ∘ c`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8.
-/

public section

namespace Representation.IntertwiningMap

/-- Equivariant endomorphisms form a ring under composition and pointwise addition. -/
instance instRing {A G V : Type*} [CommSemiring A] [Monoid G] [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) : Ring (IntertwiningMap ρ ρ) where

variable {A G V W : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}

/-- A central intertwining endomorphism commutes with every intertwining endomorphism, pointwise. -/
private theorem apply_apply_comm {c : IntertwiningMap ρ ρ}
    (hc : c ∈ Subalgebra.center A (IntertwiningMap ρ ρ)) (b : IntertwiningMap ρ ρ) (v : V) :
    b (c v) = c (b v) := by
  simpa using congr($(Subalgebra.mem_center_iff.1 hc b) v)

/-- A section `s` of `p` is a right inverse of `p` pointwise: `p (s w) = w`. -/
private theorem apply_apply_of_comp_eq_id {p : IntertwiningMap ρ σ} {s : IntertwiningMap σ ρ}
    (h : p.comp s = id σ) (w : W) : p (s w) = w := by
  simpa using congr($h w)

/-- The compression `p ∘ c ∘ s` of a central endomorphism `c` intertwines `c` with itself along
every intertwining map `χ : ρ → σ`. The underlying statement of `centerCompress_comp`. -/
private theorem compress_comp {p : IntertwiningMap ρ σ} {s : IntertwiningMap σ ρ}
    (h : p.comp s = id σ) {c : IntertwiningMap ρ ρ}
    (hc : c ∈ Subalgebra.center A (IntertwiningMap ρ ρ)) (χ : IntertwiningMap ρ σ) :
    (p.comp (c.comp s)).comp χ = χ.comp c := by
  ext v
  -- `χ = p ∘ (s ∘ χ)`, and the endomorphism `s ∘ χ` of `ρ` commutes with `c`.
  have := apply_apply_comm hc (s.comp χ) v
  simp only [comp_apply] at this
  simp only [toLinearMap_apply, comp_apply]
  rw [← this, apply_apply_of_comp_eq_id h]

/-- The compression `p ∘ c ∘ s` of a central endomorphism `c` of `ρ` is central in `End_G(σ)`. -/
private theorem compress_mem_center {p : IntertwiningMap ρ σ} {s : IntertwiningMap σ ρ}
    (h : p.comp s = id σ) {c : IntertwiningMap ρ ρ}
    (hc : c ∈ Subalgebra.center A (IntertwiningMap ρ ρ)) :
    p.comp (c.comp s) ∈ Subalgebra.center A (IntertwiningMap σ σ) := by
  refine Subalgebra.mem_center_iff.2 fun b ↦ IntertwiningMap.ext <| LinearMap.ext fun w ↦ ?_
  -- Write `b = (b ∘ p) ∘ s` and move `b ∘ p : ρ → σ` across the compression.
  have := congr($(compress_comp h hc (b.comp p)) (s w))
  simp only [comp_apply, apply_apply_of_comp_eq_id h] at this
  simp only [toLinearMap_apply, mul_apply, comp_apply]
  exact this.symm

variable (p : IntertwiningMap ρ σ) (s : IntertwiningMap σ ρ) (h : p.comp s = id σ)

/-- **Compression of central endomorphisms along a retraction.** For intertwining maps
`p : ρ → σ` and `s : σ → ρ` with `p ∘ s = 1`, the `A`-algebra homomorphism `c ↦ p ∘ c ∘ s` from
the centre of `End_G(ρ)` to the centre of `End_G(σ)`. -/
def centerCompress :
    Subalgebra.center A (IntertwiningMap ρ ρ) →ₐ[A] Subalgebra.center A (IntertwiningMap σ σ) where
  toFun c := ⟨p.comp ((c : IntertwiningMap ρ ρ).comp s), compress_mem_center h c.property⟩
  map_one' := Subtype.ext h
  map_mul' c d := Subtype.ext <| by
    have := compress_comp h c.property p
    ext w
    simpa using congr($this ((d : IntertwiningMap ρ ρ) (s w))).symm
  map_zero' := Subtype.ext <| by ext; simp
  map_add' c d := Subtype.ext <| by ext; simp
  commutes' a := Subtype.ext <| by
    ext w
    simpa using congr(a • $h w)

/-- The compression of `c` is `p ∘ c ∘ s`. -/
@[simp]
theorem coe_centerCompress (c : Subalgebra.center A (IntertwiningMap ρ ρ)) :
    (centerCompress p s h c : IntertwiningMap σ σ) = p.comp ((c : IntertwiningMap ρ ρ).comp s) :=
  (rfl)

/-- **Intertwining maps `ρ → σ` intertwine a central element with its compression**:
`d ∘ χ = χ ∘ c` for the compression `d` of `c` and every intertwining map `χ : ρ → σ`. -/
theorem centerCompress_comp (c : Subalgebra.center A (IntertwiningMap ρ ρ))
    (χ : IntertwiningMap ρ σ) :
    (centerCompress p s h c : IntertwiningMap σ σ).comp χ = χ.comp c :=
  compress_comp h c.property χ

/-- **Intertwining maps `σ → ρ` intertwine a central element with its compression**:
`ψ ∘ d = c ∘ ψ` for the compression `d` of `c` and every intertwining map `ψ : σ → ρ`. -/
theorem comp_centerCompress (c : Subalgebra.center A (IntertwiningMap ρ ρ))
    (ψ : IntertwiningMap σ ρ) :
    ψ.comp (centerCompress p s h c : IntertwiningMap σ σ) = (c : IntertwiningMap ρ ρ).comp ψ := by
  ext w
  -- `ψ ∘ p` is an endomorphism of `ρ`, so it commutes with `c`.
  have := apply_apply_comm c.property (ψ.comp p) (s w)
  simp only [comp_apply, apply_apply_of_comp_eq_id h] at this
  simpa using this

/-- **The compression is characterized by the retraction**: the compression of `c` is the central
element `d` with `d ∘ p = p ∘ c`. In particular it does not depend on the section `s`. -/
theorem centerCompress_eq_iff {c : Subalgebra.center A (IntertwiningMap ρ ρ)}
    {d : Subalgebra.center A (IntertwiningMap σ σ)} :
    centerCompress p s h c = d ↔
      (d : IntertwiningMap σ σ).comp p = p.comp (c : IntertwiningMap ρ ρ) := by
  refine ⟨fun hd ↦ hd ▸ centerCompress_comp p s h c p, fun hd ↦ Subtype.ext ?_⟩
  ext w
  simpa [apply_apply_of_comp_eq_id h] using congr($hd (s w)).symm

end Representation.IntertwiningMap
