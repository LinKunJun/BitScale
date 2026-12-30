import Mathlib.Tactic.DeriveFintype
import SnakeTranslate
import SamplingConclusion
namespace BitScale.Projected
open Prices BitScale.Projected.Array
noncomputable section
open scoped Classical
deriving instance Fintype for Channel
deriving instance Fintype for Priv
deriving instance Fintype for Signal
deriving instance Fintype for Role
deriving instance Fintype for Base
deriving instance Fintype for EqID
deriving instance Fintype for More
end
end BitScale.Projected
