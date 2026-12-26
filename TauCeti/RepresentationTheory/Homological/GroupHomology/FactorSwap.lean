/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.AntisymSquare
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Kunneth
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Homological.GroupHomology.CrossEffect
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The exchange of the factors of `G × G` on homology

For a group `G`, let `σ` be the automorphism `(a, b) ↦ (b, a)` of `G × G`, and let `δ` be the
diagonal `a ↦ (a, a)`. Since `σ ∘ δ = δ`, for trivial coefficients `V` the maps

`H_q(G, V) --δ_*--> H_q(G × G, V) --(1 - σ_*)--> H_q(G × G, V)`

form a complex, `TauCeti.groupHomology.swapShortComplex`. Its homology is the quotient of the
`σ_*`-invariant classes by the diagonal ones, and the cokernel of its second map is the module of
`σ_*`-coinvariants of `H_q(G × G, V)`. These groups appear in the homology of `GL₂` of a field, for
which `G × G` is the diagonal torus and `σ` is conjugation by the Weyl element. This file computes
them in low degrees.

* In degree one, every invariant class is diagonal. For a commutative group `A`, the multiplication
  `A × A → A` identifies the coinvariants with `H₁(A, V)`.
* In degree two, for a commutative group `A` and integral coefficients, the coinvariants are
  `⋀²A × (A ⊗ A) / ⟨a ⊗ b + b ⊗ a⟩`. The second factor is the cokernel
  `TauCeti.antisymSquare ℤ A` of `1 + τ` and not the exterior square: `σ_*` acts on the summand
  `A ⊗ A` of `H₂(A × A, ℤ)` by `a ⊗ b ↦ -(b ⊗ a)`, so the class of `a ⊗ a` is killed by two but
  need not vanish.

## Main definitions

* `TauCeti.groupHomology.swapShortComplex`: the complex above.
* `TauCeti.groupHomology.h2ProdSelfToExteriorAntisym`: the map from `H₂(A × A, ℤ)` to
  `⋀²A × antisymSquare ℤ A`.

## Main results

* `TauCeti.groupHomology.exact_swapShortComplex_one`: the complex is exact in degree one.
* `TauCeti.groupHomology.exact_swap_mul_one`: in degree one, the multiplication identifies the
  coinvariants with `H₁(A, V)`.
* `TauCeti.groupHomology.exact_swap_h2ProdSelfToExteriorAntisym`: the coinvariants in degree two.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5, the proof of Theorem VI.5.7 and Exercise VI.5.2.
-/

public section

noncomputable section

open CategoryTheory Rep
open scoped TensorProduct

universe u

namespace TauCeti.groupHomology

open _root_.groupHomology

/-- For the diagonal `δ : G → G × G` and the exchange `σ` of the two factors, the complex
`H_q(G, V) --δ_*--> H_q(G × G, V) --(1 - σ_*)--> H_q(G × G, V)`. Its homology is the quotient of
the `σ_*`-invariant classes by the diagonal ones, and the cokernel of its second map is the module
of `σ_*`-coinvariants. -/
abbrev swapShortComplex (k G : Type u) [CommRing k] [Group G] (V : Type u) [AddCommGroup V]
    [Module k V] (q : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk
    (map ((MonoidHom.id G).prod (MonoidHom.id G)) (isIntertwiningMap_trivial (R := k) V _).toRes q)
    (𝟙 (groupHomology (Rep.trivial k (G × G) V) q) -
      map (MulEquiv.prodComm : G × G ≃* G × G).toMonoidHom
        (isIntertwiningMap_trivial (R := k) V _).toRes q) (by
    rw [Preadditive.comp_sub, Category.comp_id, map_trivial_comp_map, sub_eq_zero]
    exact map_trivial_congr V (MonoidHom.ext fun _ ↦ rfl) q)

section DegreeOne

variable (k : Type u) {G A : Type u} [CommRing k] [Group G] [CommGroup A] (V : Type u)
  [AddCommGroup V] [Module k V]

/-- The class of `(a, b)` in `H₁(G × G, V)` is the sum of those of `(a, 1)` and `(1, b)`. -/
private theorem id_eq_fst_inl_add_snd_inr :
    𝟙 (groupHomology (Rep.trivial k (G × G) V) 1) =
      map (MonoidHom.fst G G) (isIntertwiningMap_trivial V _).toRes 1 ≫
          map (MonoidHom.inl G G) (isIntertwiningMap_trivial V _).toRes 1 +
        map (MonoidHom.snd G G) (isIntertwiningMap_trivial V _).toRes 1 ≫
          map (MonoidHom.inr G G) (isIntertwiningMap_trivial V _).toRes 1 := by
  rw [map_trivial_comp_map, map_trivial_comp_map, ← map_trivial_id]
  exact map_trivial_eq_add_of_mul V fun x ↦ by simp

/-- In degree one, a class of `G × G` differs from a diagonal class by a value of `1 - σ_*`,
followed by a homomorphism: `1 = fst_* ≫ δ_* + (1 - σ_*) ≫ snd_* ≫ inr_*`. -/
private theorem id_eq_fst_diag_add_swap :
    𝟙 (groupHomology (Rep.trivial k (G × G) V) 1) =
      map (MonoidHom.fst G G) (isIntertwiningMap_trivial V _).toRes 1 ≫
          map ((MonoidHom.id G).prod (MonoidHom.id G)) (isIntertwiningMap_trivial V _).toRes 1 +
        (𝟙 _ - map (MulEquiv.prodComm : G × G ≃* G × G).toMonoidHom
            (isIntertwiningMap_trivial V _).toRes 1) ≫
          map (MonoidHom.snd G G) (isIntertwiningMap_trivial V _).toRes 1 ≫
            map (MonoidHom.inr G G) (isIntertwiningMap_trivial V _).toRes 1 := by
  have hσ : (MonoidHom.snd G G).comp (MulEquiv.prodComm : G × G ≃* G × G).toMonoidHom =
      MonoidHom.fst G G := by ext; simp
  rw [map_trivial_eq_add_of_mul V (f := MonoidHom.inl G G) (g := MonoidHom.inr G G)
      (h := (MonoidHom.id G).prod (MonoidHom.id G)) fun x ↦ by simp,
    Preadditive.comp_add, Preadditive.sub_comp, Category.id_comp, map_trivial_comp_map_assoc,
    map_trivial_congr V hσ]
  nth_rw 1 [id_eq_fst_inl_add_snd_inr]
  abel

/-- In degree one, a class of `A × A` differs from the class of its product, placed in the first
factor, by a multiple of `1 - σ_*`. -/
private theorem id_eq_mul_inl_sub_swap :
    𝟙 (groupHomology (Rep.trivial k (A × A) V) 1) =
      map (mulMonoidHom (α := A)) (isIntertwiningMap_trivial V _).toRes 1 ≫
          map (MonoidHom.inl A A) (isIntertwiningMap_trivial V _).toRes 1 -
        (map (MonoidHom.snd A A) (isIntertwiningMap_trivial V _).toRes 1 ≫
          map (MonoidHom.inl A A) (isIntertwiningMap_trivial V _).toRes 1) ≫
            (𝟙 _ - map (MulEquiv.prodComm : A × A ≃* A × A).toMonoidHom
              (isIntertwiningMap_trivial V _).toRes 1) := by
  have hσ : (MulEquiv.prodComm : A × A ≃* A × A).toMonoidHom.comp (MonoidHom.inl A A) =
      MonoidHom.inr A A := by ext <;> simp
  rw [map_trivial_eq_add_of_mul V (f := MonoidHom.fst A A) (g := MonoidHom.snd A A)
      (h := mulMonoidHom) fun x ↦ by simp,
    Preadditive.add_comp, Preadditive.comp_sub, Category.comp_id, Category.assoc,
    map_trivial_comp_map V (MonoidHom.inl A A), map_trivial_congr V hσ]
  nth_rw 1 [id_eq_fst_inl_add_snd_inr]
  abel

/-- **Invariant classes in degree one are diagonal.** A class of `H₁(G × G, V)` fixed by the
exchange of the factors comes from `H₁(G, V)` along the diagonal. -/
theorem exact_swapShortComplex_one : (swapShortComplex k G V 1).Exact := by
  refine (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
    ⟨map (MonoidHom.fst G G) (isIntertwiningMap_trivial V _).toRes 1 x, ?_⟩
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (id_eq_fst_diag_add_swap k (G := G) V)) x
  rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, ModuleCat.hom_comp (_ - _),
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, add_zero] at h
  exact h.symm

/-- The exchange of the factors of `A × A` does not change the product, so `1 - σ_*` followed by the
map induced by the multiplication is zero. -/
@[reassoc]
theorem swapShortComplex_g_comp_map_mul (q : ℕ) :
    (swapShortComplex k A V q).g ≫
      map (mulMonoidHom (α := A)) (isIntertwiningMap_trivial V _).toRes q = 0 := by
  rw [Preadditive.sub_comp, Category.id_comp, map_trivial_comp_map, sub_eq_zero]
  exact map_trivial_congr V (by ext; simp [mul_comm]) q

/-- The multiplication `A × A → A` induces epimorphisms on homology: it is split by
`a ↦ (a, 1)`. -/
instance epi_map_mul (q : ℕ) :
    Epi (map (mulMonoidHom (α := A)) (isIntertwiningMap_trivial (R := k) V _).toRes q) := by
  refine epi_of_epi_fac (f := map (MonoidHom.inl A A) (isIntertwiningMap_trivial V _).toRes q)
    (h := 𝟙 _) ?_
  rw [map_trivial_comp_map, ← map_trivial_id]
  exact map_trivial_congr V (by ext; simp) q

/-- **The coinvariants in degree one.** For a commutative group `A`, the sequence
`H₁(A × A, V) --(1 - σ_*)--> H₁(A × A, V) ⟶ H₁(A, V)`, whose second map is induced by the
multiplication, is exact. As this map is an epimorphism (`TauCeti.groupHomology.epi_map_mul`), it
identifies the coinvariants of the exchange of the factors with `H₁(A, V)`. -/
theorem exact_swap_mul_one :
    (ShortComplex.mk _ _ (swapShortComplex_g_comp_map_mul k (A := A) V 1)).Exact := by
  refine (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦
    ⟨-(map (MonoidHom.snd A A) (isIntertwiningMap_trivial V _).toRes 1 ≫
      map (MonoidHom.inl A A) (isIntertwiningMap_trivial V _).toRes 1) x, ?_⟩
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (id_eq_mul_inl_sub_swap k (A := A) V)) x
  rw [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, ModuleCat.hom_comp (_ ≫ _),
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, zero_sub] at h
  rw [map_neg]
  exact h.symm

end DegreeOne

section DegreeTwo

variable (A : Type) [CommGroup A]

/-- The map `H₂(A × A, ℤ) → ⋀²A × antisymSquare ℤ A` which, in terms of the Künneth decomposition
`H₂(A × A, ℤ) ≃ H₂(A, ℤ) × H₂(A, ℤ) × (A ⊗ A)` and of `⋀²A ≃ H₂(A, ℤ)`, adds the first two
components and sends `a ⊗ b` to `a ∧ b`. It identifies its target with the coinvariants of the
exchange of the factors (`TauCeti.groupHomology.exact_swap_h2ProdSelfToExteriorAntisym`). -/
def h2ProdSelfToExteriorAntisym :
    H2 (Rep.trivial ℤ (A × A) ℤ) →+ ⋀[ℤ]^2 (Additive A) × antisymSquare ℤ (Additive A) :=
  (((exteriorSquareEquivH2 A).symm.toAddMonoidHom.coprod
      ((exteriorSquareEquivH2 A).symm.toAddMonoidHom.comp (AddMonoidHom.fst _ _))).prod
    ((TensorProduct.lift (antisymSquare.mk ℤ (Additive A))).toAddMonoidHom.comp
      ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))).comp (h2ProdEquiv A A).toAddMonoidHom

/-- The map `TauCeti.groupHomology.h2ProdSelfToExteriorAntisym` in terms of the Künneth
components. -/
theorem h2ProdSelfToExteriorAntisym_apply (z : H2 (Rep.trivial ℤ (A × A) ℤ)) :
    h2ProdSelfToExteriorAntisym A z =
      ((exteriorSquareEquivH2 A).symm (h2ProdEquiv A A z).1 +
          (exteriorSquareEquivH2 A).symm (h2ProdEquiv A A z).2.1,
        TensorProduct.lift (antisymSquare.mk ℤ (Additive A)) (h2ProdEquiv A A z).2.2) :=
  (rfl)

variable {A}

/-- The homological commutator `⟨x, y⟩` of `A × A` goes to `x.1 ∧ y.1 + x.2 ∧ y.2` in `⋀²A` and to
`x.1 ∧ y.2 + x.2 ∧ y.1` in `antisymSquare ℤ A`. -/
@[simp]
theorem h2ProdSelfToExteriorAntisym_homologicalCommutator (x y : A × A) :
    h2ProdSelfToExteriorAntisym A (homologicalCommutator ℤ (Commute.all x y)) =
      (exteriorPower.ιMulti ℤ 2 ![Additive.ofMul x.1, Additive.ofMul y.1] +
          exteriorPower.ιMulti ℤ 2 ![Additive.ofMul x.2, Additive.ofMul y.2],
        antisymSquare.mk ℤ (Additive A) (Additive.ofMul x.1) (Additive.ofMul y.2) +
          antisymSquare.mk ℤ (Additive A) (Additive.ofMul x.2) (Additive.ofMul y.1)) := by
  rw [h2ProdSelfToExteriorAntisym_apply, h2ProdEquiv_homologicalCommutator]
  simp [antisymSquare.mk_swap (Additive.ofMul x.2), sub_eq_add_neg]

/-- Every element of `⋀²A × antisymSquare ℤ A` comes from `H₂(A × A, ℤ)`. -/
theorem h2ProdSelfToExteriorAntisym_surjective :
    Function.Surjective (h2ProdSelfToExteriorAntisym A) := by
  rintro ⟨ω, s⟩
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ s
  refine ⟨(h2ProdEquiv A A).symm (exteriorSquareEquivH2 A ω, 0, t), ?_⟩
  rw [h2ProdSelfToExteriorAntisym_apply, AddEquiv.apply_symm_apply, antisymSquare.lift_mk_eq_mkQ,
    LinearEquiv.symm_apply_apply, map_zero, add_zero]

/-- The Künneth components of `z - σ_*(z)`. -/
private theorem h2ProdEquiv_swapShortComplex_g (z : H2 (Rep.trivial ℤ (A × A) ℤ)) :
    h2ProdEquiv A A ((swapShortComplex ℤ A ℤ 2).g z) =
      ((h2ProdEquiv A A z).1 - (h2ProdEquiv A A z).2.1,
        (h2ProdEquiv A A z).2.1 - (h2ProdEquiv A A z).1,
        (h2ProdEquiv A A z).2.2 + TensorProduct.comm ℤ _ _ (h2ProdEquiv A A z).2.2) := by
  have h : (swapShortComplex ℤ A ℤ 2).g z =
      z - map (MulEquiv.prodComm : A × A ≃* A × A).toMonoidHom
        (isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2 z :=
    congr($(ModuleCat.hom_sub (𝟙 _) _) z)
  rw [h, map_sub, h2ProdEquiv_map_prodComm _
    (Representation.IsIntertwiningMap.toRes_hom_apply _ _)]
  simp [Prod.ext_iff]

/-- **The coinvariants in degree two.** For a commutative group `A`, the sequence
`H₂(A × A, ℤ) --(1 - σ_*)--> H₂(A × A, ℤ) ⟶ ⋀²A × antisymSquare ℤ A` is exact, where `σ` exchanges
the factors. As its second map is surjective
(`TauCeti.groupHomology.h2ProdSelfToExteriorAntisym_surjective`), it identifies the coinvariants of
`σ_*` with `⋀²A × antisymSquare ℤ A`. -/
theorem exact_swap_h2ProdSelfToExteriorAntisym :
    Function.Exact (swapShortComplex ℤ A ℤ 2).g (h2ProdSelfToExteriorAntisym A) := by
  intro z
  rw [h2ProdSelfToExteriorAntisym_apply, antisymSquare.lift_mk_eq_mkQ, Prod.mk_eq_zero, ← map_add,
    EmbeddingLike.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨h₁, s, hs⟩
    refine ⟨(h2ProdEquiv A A).symm ((h2ProdEquiv A A z).1, 0, s), (h2ProdEquiv A A).injective ?_⟩
    rw [h2ProdEquiv_swapShortComplex_g, AddEquiv.apply_symm_apply]
    exact Prod.ext (sub_zero _) (Prod.ext (by simpa using neg_eq_of_add_eq_zero_right h₁) hs)
  · rintro ⟨w, rfl⟩
    rw [h2ProdEquiv_swapShortComplex_g]
    exact ⟨sub_add_sub_cancel' _ _ _ |>.trans (sub_self _), _, rfl⟩

end DegreeTwo

end TauCeti.groupHomology
