/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension

/-!
# The difference cocycle of two maps of topological extensions

Let `1 → N → E → G → 1` and `1 → N → E' → G → 1` be topological extensions, and let
`e, e' : E → E'` be continuous homomorphisms over `G` that agree on `N`. The quotient
`e' x * (e x)⁻¹` is in `N` and depends only on the image of `x` in `G`. If `E'` conjugates `N` by a
given action of `G`, it is a continuous 1-cocycle of `G` with values in `N`. When `H¹(G, N)` is
trivial, this cocycle is a coboundary, so `e'` and `e` differ by conjugation with an element of `N`.

## Main definitions

* `TauCeti.TopologicalExtension.differenceCocycle`: the cocycle `e' x * (e x)⁻¹`.

## Main results

* `TauCeti.TopologicalExtension.exists_forall_eq_conj`: when `H¹(G, N)` is trivial, two maps of
  extensions that agree on `N` are conjugate by an element of `N`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2.
-/

public section

namespace TauCeti.TopologicalExtension

open NonabelianH1

variable {N E E' G : Type*} [Group N] [TopologicalSpace N] [Group E] [TopologicalSpace E]
  [Group E'] [TopologicalSpace E'] [Group G] [TopologicalSpace G]
  {T : TopologicalExtension N E G} {T' : TopologicalExtension N E' G} {e e' : E →ₜ* E'}

private theorem mul_inv_mem_range (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) (x : E) : e' x * (e x)⁻¹ ∈ T'.inl.range := by
  rw [T'.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hr, hr', mul_inv_cancel]

private theorem mul_inv_eq_of_rightHom_eq (he : ∀ n, e (T.inl n) = T'.inl n)
    (he' : ∀ n, e' (T.inl n) = T'.inl n) {x y : E} (h : T.rightHom x = T.rightHom y) :
    e' x * (e x)⁻¹ = e' y * (e y)⁻¹ := by
  have hxy : y⁻¹ * x ∈ T.inl.range := by
    rw [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  obtain ⟨n, hn⟩ := hxy
  obtain rfl : x = y * T.inl n := by rw [hn, mul_inv_cancel_left]
  rw [map_mul, map_mul, he, he']
  group

variable [MulDistribMulAction G N]

private theorem inl_smul (hact : T'.InducesAction) (y : E') (n : N) :
    T'.inl (T'.rightHom y • n) = y * T'.inl n * y⁻¹ := by
  rw [← GroupExtension.inducesAction_iff.1 hact, T'.inl_conjAct_comm]

variable [IsTopologicalGroup E']

/-- The **difference cocycle** of two maps `e, e' : E → E'` of topological extensions of `G` by `N`
that agree on `N`: its value at the image of `x : E` in `G` is `e' x * (e x)⁻¹`. -/
noncomputable def differenceCocycle (hact : T'.InducesAction) (he : ∀ n, e (T.inl n) = T'.inl n)
    (he' : ∀ n, e' (T.inl n) = T'.inl n) (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) : Cocycle G N :=
  let d (g : G) : N := (mul_inv_mem_range hr hr' (T.rightHom_surjective g).choose).choose
  have hd (x : E) : T'.inl (d (T.rightHom x)) = e' x * (e x)⁻¹ :=
    (mul_inv_mem_range hr hr' _).choose_spec.trans
      (mul_inv_eq_of_rightHom_eq he he' (T.rightHom_surjective (T.rightHom x)).choose_spec)
  { toFun := d
    continuous_toFun := by
      rw [T.isQuotientMap_rightHom.continuous_iff, T'.isEmbedding_inl.continuous_iff]
      have h : T'.inl ∘ d ∘ T.rightHom = fun x ↦ e' x * (e x)⁻¹ := funext hd
      rw [h]
      fun_prop
    map_mul' := fun g g' ↦ by
      obtain ⟨x, rfl⟩ := T.rightHom_surjective g
      obtain ⟨y, rfl⟩ := T.rightHom_surjective g'
      apply T'.inl_injective
      rw [← map_mul, hd, map_mul T'.inl, hd, ← hr x, inl_smul hact, hd, map_mul, map_mul]
      group }

/-- The value of the difference cocycle at the image of `x : E` is `e' x * (e x)⁻¹`. -/
@[simp]
theorem inl_differenceCocycle_rightHom (hact : T'.InducesAction)
    (he : ∀ n, e (T.inl n) = T'.inl n) (he' : ∀ n, e' (T.inl n) = T'.inl n)
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x)
    (x : E) :
    T'.inl (differenceCocycle hact he he' hr hr' (T.rightHom x)) = e' x * (e x)⁻¹ :=
  (mul_inv_mem_range hr hr' _).choose_spec.trans
    (mul_inv_eq_of_rightHom_eq he he' (T.rightHom_surjective (T.rightHom x)).choose_spec)

/-- **Maps of extensions are unique up to conjugation by the kernel.** If `H¹(G, N)` is trivial,
then two maps `e, e' : E → E'` of topological extensions of `G` by `N` that agree on `N` differ by
the conjugation with an element of `N`. -/
theorem exists_forall_eq_conj [Subsingleton (NonabelianH1 G N)] (hact : T'.InducesAction)
    (he : ∀ n, e (T.inl n) = T'.inl n) (he' : ∀ n, e' (T.inl n) = T'.inl n)
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) :
    ∃ n, ∀ x, e' x = (T'.inl n)⁻¹ * e x * T'.inl n := by
  obtain ⟨n, hn⟩ := mk_eq_one_iff.1
    (Subsingleton.elim (NonabelianH1.mk (differenceCocycle hact he he' hr hr')) 1)
  refine ⟨n, fun x ↦ ?_⟩
  have h := inl_differenceCocycle_rightHom hact he he' hr hr' x
  rw [hn, ← hr x, map_mul, map_inv, inl_smul hact] at h
  rw [← inv_mul_cancel_right (e' x) (e x), ← h]
  group

end TauCeti.TopologicalExtension
