import Mathlib

inductive A381190Vertex (n : ℕ)
  | alpha : A381190Vertex n
  | beta : A381190Vertex n
  | a : Fin n → A381190Vertex n
  | b : Fin n → A381190Vertex n
  deriving DecidableEq, Fintype

def a381190Adj {n : ℕ} : A381190Vertex n → A381190Vertex n → Prop
  | .alpha, .a _ => True
  | .a _, .alpha => True
  | .beta, .b _ => True
  | .b _, .beta => True
  | .a i, .b j => i = j ∨ i = finRotate n j
  | .b j, .a i => i = j ∨ i = finRotate n j
  | _, _ => False

def a381190Graph (n : ℕ) : SimpleGraph (A381190Vertex n) where
  Adj := a381190Adj
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [a381190Adj]⟩
  loopless := ⟨by intro u; cases u <;> simp [a381190Adj]⟩

def a381190Dominates {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w

def a381190Admissible {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  (a381190Dominates G S ∧ ∀ T : Set V, T ⊂ S → ¬ a381190Dominates G T) ∧
    (G.induce S).Connected

noncomputable def a381190Count (n : ℕ) : ℕ :=
  if 3 ≤ n then Nat.card {S : Set (A381190Vertex n) // a381190Admissible (a381190Graph n) S}
  else 0

def wishpool_target_prop : Prop :=
  PowerSeries.mk (fun n => (a381190Count n : ℚ)) =
    -2 * PowerSeries.X^3 * (4 * PowerSeries.X^5 + 8 * PowerSeries.X^4 +
      4 * PowerSeries.X^3 - 9 * PowerSeries.X^2 - 8 * PowerSeries.X - 3) *
      ((PowerSeries.X^3 + PowerSeries.X^2 - 1)^2)⁻¹
