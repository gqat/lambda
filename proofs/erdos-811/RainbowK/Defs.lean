/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-! The definitions `SimpleGraph.IsRainbow` (from
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean), `Erdos811.IsBalanced`
and `Erdos811.HasRainbowProperty` are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/ErdosProblems/811.lean,
without the `@[category]` attribute. -/

open Filter SimpleGraph

namespace SimpleGraph

/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

end SimpleGraph

namespace Erdos811

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. For $m \ge 2$ and $n \equiv 1 \pmod m$ this is
$\lfloor n/m \rfloor$, as on the problem page. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`. -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

end Erdos811

end
