module
import SquareFunction
#print axioms SquareFunction.Path.C
#print axioms SquareFunction.Path.increment
#print axioms SquareFunction.Path.Q
#print axioms SquareFunction.Path.Q_nonneg
#print axioms SquareFunction.Path.Q_succ
#print axioms SquareFunction.Path.Q_mono
#print axioms SquareFunction.Path.square_path
#print axioms SquareFunction.Path.predictable_summation
#print axioms SquareFunction.Path.high_moment_path
#print axioms SquareFunction.Mean.real_holder
#print axioms SquareFunction.Mean.q
#print axioms SquareFunction.Mean.expected_path
#print axioms SquareFunction.Mean.power_conj
#print axioms SquareFunction.Mean.weighted_first_holder
#print axioms SquareFunction.Mean.scalar_square_absorb
#print axioms SquareFunction.Bound.squareConstant
#print axioms SquareFunction.Bound.square_function

example (d : ℕ → ℝ) : Monotone (SquareFunction.Path.Q d) :=
  SquareFunction.Path.Q_mono d
