/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Two
public import TauCeti.RepresentationTheory.Continuous.Unitary.Induced
import TauCeti.GroupTheory.TransversalWord

/-!
# Representations induced from subgroups of index two

Let `K` be a subgroup of index two in `G`, let `s ∈ G` with `s ∉ K`, and let `π` be a representation
of `K` on `V`. A vector of the induced representation `ContRepresentation.induced π` is determined
by its values at `1` and `s` in the function model (`ContRepresentation.inducedEval`), and these
values are arbitrary. So the induced representation acts on `V × V`: an element `k` of `K` acts on
the first component by `π k` (`ContRepresentation.inducedEval_one_induced`) and on the second by
`π (s⁻¹ k s)` (`ContRepresentation.inducedEval_induced_of_conj_eq`).

## Main declarations

* `ContRepresentation.inducedEquivProd`: the linear equivalence `f ↦ (φ_f(1), φ_f(s))` of the space
  of the induced representation with `V × V`.
* `ContRepresentation.inducedEval_one_inducedEquivProd_symm`,
  `ContRepresentation.inducedEval_inducedEquivProd_symm`: the two values of the vector
  corresponding to a pair.
* `ContRepresentation.norm_sq_eq_norm_sq_inducedEval_one_add_norm_sq_inducedEval`:
  for unitary `π`, the equivalence is isometric for the `L²` norm on `V × V`.
-/

public section

noncomputable section

open QuotientGroup

namespace ContRepresentation

section Ring

variable {𝕜 G V : Type*} [Ring 𝕜] [Group G] {K : Subgroup G}
  [NormedAddCommGroup V] [Module 𝕜 V] (π : ContRepresentation 𝕜 K V)

/-- A vector of a representation induced from a subgroup of index two is determined by its values
at `1` and at one element outside the subgroup. -/
theorem ext_inducedEval_of_index_two (hK : K.index = 2) {s : G} (hs : s ∉ K)
    {f f' : PiLp 2 fun _ : G ⧸ K ↦ V} (h1 : inducedEval π 1 f = inducedEval π 1 f')
    (h2 : inducedEval π s f = inducedEval π s f') : f = f' := by
  refine ext_inducedEval π (Subgroup.indexTwoTransversal_mk hK hs) fun x ↦ ?_
  by_cases hx : x = (1 : G)
  · rwa [hx, Subgroup.indexTwoTransversal_mk_one]
  · rwa [Subgroup.indexTwoTransversal_of_ne s hx]

/-- For a subgroup `K` of index two and `s ∉ K`, the space of the representation induced from `π`
is `V × V`, through the values at `1` and `s` in the function model. -/
def inducedEquivProd (hK : K.index = 2) {s : G} (hs : s ∉ K) :
    (PiLp 2 fun _ : G ⧸ K ↦ V) ≃ₗ[𝕜] V × V :=
  .ofBijective ((inducedEval π 1).toLinearMap.prod (inducedEval π s).toLinearMap) <| by
    classical
    refine ⟨fun f f' h ↦ ?_, fun v ↦ ?_⟩
    · have h' := Prod.ext_iff.1 h
      exact ext_inducedEval_of_index_two π hK hs h'.1 h'.2
    · have ht := inducedEval_inducedMk π (Subgroup.indexTwoTransversal_mk hK hs)
        fun x ↦ if x = (1 : G) then v.1 else v.2
      refine ⟨inducedMk π (K.indexTwoTransversal s) fun x ↦ if x = (1 : G) then v.1 else v.2,
        Prod.ext ?_ ?_⟩
      · simpa using ht (1 : G)
      · simpa [Subgroup.indexTwoTransversal_of_ne s (TauCeti.mk_ne_mk_one_of_notMem hs),
          TauCeti.mk_ne_mk_one_of_notMem hs] using ht (s : G)

@[simp]
theorem inducedEquivProd_apply (hK : K.index = 2) {s : G} (hs : s ∉ K)
    (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    inducedEquivProd π hK hs f = (inducedEval π 1 f, inducedEval π s f) :=
  (rfl)

/-- The vector corresponding to the pair `v` has value `v.1` at `1`. -/
@[simp]
theorem inducedEval_one_inducedEquivProd_symm (hK : K.index = 2) {s : G} (hs : s ∉ K) (v : V × V) :
    inducedEval π 1 ((inducedEquivProd π hK hs).symm v) = v.1 :=
  congrArg Prod.fst ((inducedEquivProd π hK hs).apply_symm_apply v)

/-- The vector corresponding to the pair `v` has value `v.2` at `s`. -/
@[simp]
theorem inducedEval_inducedEquivProd_symm (hK : K.index = 2) {s : G} (hs : s ∉ K) (v : V × V) :
    inducedEval π s ((inducedEquivProd π hK hs).symm v) = v.2 :=
  congrArg Prod.snd ((inducedEquivProd π hK hs).apply_symm_apply v)

end Ring

/-- For a unitary representation of a subgroup of index two, the square of the norm of a vector
of the induced representation is the sum of the squares of the norms of its two components. -/
theorem norm_sq_eq_norm_sq_inducedEval_one_add_norm_sq_inducedEval {𝕜 G V : Type*} [RCLike 𝕜]
    [Group G] {K : Subgroup G} [Fintype (G ⧸ K)] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {π : ContRepresentation 𝕜 K V} (hπ : π.IsUnitary) (hK : K.index = 2) {s : G} (hs : s ∉ K)
    (f : PiLp 2 fun _ : G ⧸ K ↦ V) :
    ‖f‖ ^ 2 = ‖inducedEval π 1 f‖ ^ 2 + ‖inducedEval π s f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, TauCeti.sum_quotient_eq_add_of_index_two hK hs, inducedEval_apply,
    inducedEval_apply, hπ.norm_map, hπ.norm_map]

end ContRepresentation
