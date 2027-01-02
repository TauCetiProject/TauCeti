/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Semilinear.Fiber
public import TauCeti.RepresentationTheory.Symplectic.BaseChange

/-!
# The fibres `V_ψ` of a symplectic pair, and symplectic pairs over split algebras

Let `(A, V)` be a symplectic pair with similitude line `L`, for a group `G` acting on the
commutative `k`-algebra `A` by `k`-algebra automorphisms, and let `ψ : A →ₐ[k] k` be a point of
`A`, with stabilizer `G_ψ` under the right action of `G` on `Σ_A = A →ₐ[k] k`. The *fibre* of the
pair at `ψ` is the symplectic representation of `G_ψ`

```text
V_ψ = κ(ψ) ⊗_A V,   L_ψ = κ(ψ) ⊗_A L,   ω_ψ (1 ⊗ x, 1 ⊗ y) = 1 ⊗ ω (x, y),
```

over the residue ring `κ(ψ) = A ⧸ ker ψ`, which `ψ` identifies with `k`; so `V_ψ = k ⊗_{A,ψ} V`.
It is the extension of scalars along `A → κ(ψ)` of the restriction of `(A, V)` to `G_ψ`.

When `A` is split (the set `Σ_A` is finite and evaluation `A → (Σ_A → k)` is bijective, as for
`A = kⁿ` over a field `k`) and `G` acts transitively on `Σ_A`, the maps
`x ↦ (g ↦ 1 ⊗ g • x)` identify `V` and `L` with the modules `Ind_{G_ψ}^G V_ψ` and
`Ind_{G_ψ}^G L_ψ` induced from the fibre (`AlgHom.toCoindFiber_bijective`), and under these
identifications the pairing `ω` becomes the pointwise pairing `ω_ψ`
(`TauCeti.EquivariantSymplecticModule.toCoindFiber_form`). Thus a symplectic pair over a split
algebra whose points form one orbit is induced from the symplectic representation `V_ψ` of
`G_ψ`. For example, when `G` acts on `A = ℚ_p × ℚ_p` through a quotient `ℤ/2` swapping the
factors, it is `Ind_H^G W` with `H = G_ψ` the index-two kernel of `G → ℤ/2` and `W = V_ψ`.
Without transitivity, `V` is still the product of its fibres over all points of `A`
(`AlgHom.pi_toFiber_bijective`).

## Main definitions

* `TauCeti.EquivariantSymplecticModule.fiber`: the fibre `V_ψ` of a symplectic pair at a point
  `ψ`, a symplectic representation of the stabilizer of `ψ`.

## Main results

* `TauCeti.EquivariantSymplecticModule.fiber_def`: the fibre is the extension of scalars along
  `A → κ(ψ)` of the restriction to `G_ψ`.
* `TauCeti.EquivariantSymplecticModule.fiber_form_toFiber`:
  `ω_ψ (1 ⊗ x, 1 ⊗ y) = 1 ⊗ ω (x, y)`.
* `TauCeti.EquivariantSymplecticModule.toCoindFiber_form`: the maps of `V` and `L` to the modules
  induced from the fibre carry `ω` to the pointwise pairing `ω_ψ`.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Definition 4.4, Example 4.5 and §6.1.
-/

public section

namespace TauCeti

namespace EquivariantSymplecticModule

variable {k A V L G : Type*} [CommRing k] [CommRing A] [Algebra k A] [Group G]
  [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommGroup V] [Module A V] [DistribMulAction G V] [SMulDistribClass G A V]
  [AddCommGroup L] [Module A L] [DistribMulAction G L] [SMulDistribClass G A L]
  (M : EquivariantSymplecticModule G A V L) (ψ : A →ₐ[k] k)

/-- The **fibre** `V_ψ = κ(ψ) ⊗_A V` of a symplectic pair `(A, V)` at a point `ψ` of `A`: a
symplectic representation of the stabilizer `G_ψ` of `ψ` over the residue ring
`κ(ψ) = A ⧸ ker ψ ≅ k`, with similitude line `L_ψ = κ(ψ) ⊗_A L` and pairing
`ω_ψ (1 ⊗ x, 1 ⊗ y) = 1 ⊗ ω (x, y)`. It is the extension of scalars along `A → κ(ψ)` of the
restriction of `(A, V)` to `G_ψ`. -/
noncomputable def fiber :
    EquivariantSymplecticModule (ψ.stabilizer G) (A ⧸ RingHom.ker (ψ : A →+* k)) (ψ.Fiber V)
      (ψ.Fiber L) :=
  (M.restrict (ψ.stabilizer G).subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).baseChange _

/-- The fibre of a symplectic pair at `ψ` is the extension of scalars along `A → κ(ψ)` of its
restriction to the stabilizer of `ψ`; this makes the universal property of extension of scalars
(`TauCeti.EquivariantSymplecticModule.liftBaseChange`) available for it. -/
theorem fiber_def :
    M.fiber ψ =
      (M.restrict (ψ.stabilizer G).subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).baseChange _ :=
  (rfl)

/-- The pairing of the fibre on the images of two vectors: `ω_ψ (1 ⊗ x, 1 ⊗ y) = 1 ⊗ ω (x, y)`. -/
theorem fiber_form_toFiber (x y : V) :
    (M.fiber ψ).form (ψ.toFiber V x) (ψ.toFiber V y) = ψ.toFiber L (M.form x y) := by
  simp [fiber, restrict_form M (ψ.stabilizer G).subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]

/-- The pairing of the fibre on pure tensors: `ω_ψ (b ⊗ x, b' ⊗ y) = (b * b') ⊗ ω (x, y)`. -/
@[simp]
theorem fiber_form_tmul_tmul (b b' : A ⧸ RingHom.ker (ψ : A →+* k)) (x y : V) :
    (M.fiber ψ).form (SemilinearTensor.tmul A b x) (SemilinearTensor.tmul A b' y) =
      SemilinearTensor.tmul A (b * b') (M.form x y) := by
  simp [fiber, restrict_form M (ψ.stabilizer G).subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]

/-- **The maps to the modules induced from a fibre carry `ω` to the pointwise pairing `ω_ψ`**:
under the maps `x ↦ (g ↦ 1 ⊗ g • x)` of `V` and `L` to the modules induced from the fibre at `ψ`,
the pairing `ω` becomes the pairing `ω_ψ` of the fibre, value by value. When `A` is split and `G`
acts transitively on its points these maps are bijective (`AlgHom.toCoindFiber_bijective`), so
that `(V, L, ω)` is induced from `(V_ψ, L_ψ, ω_ψ)`. -/
theorem toCoindFiber_form (x y : V) (g : G) :
    ψ.toCoindFiber G L (M.form x y) g =
      (M.fiber ψ).form (ψ.toCoindFiber G V x g) (ψ.toCoindFiber G V y g) := by
  simp [M.smul_form]

end EquivariantSymplecticModule

end TauCeti
