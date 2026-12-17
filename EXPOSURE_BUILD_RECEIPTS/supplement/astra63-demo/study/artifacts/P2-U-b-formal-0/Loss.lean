import Mathlib
set_option maxHeartbeats 4000000
noncomputable section

def loss (u v z : ℝ) :=
  (160 + 1*u + 2*v)*z^1 +
  (1230 + 11*u + 12*v)*z^2 +
  (4988 + 55*u + 32*v)*z^3 +
  (14494 + 165*u + 56*v)*z^4 +
  (31928 + 330*u + 102*v)*z^5 +
  (50692 + 462*u + 268*v + v^2)*z^6 +
  (37168 + 462*u)*z^7 +
  (28687 + 330*u)*z^8 +
  (15112 + 165*u)*z^9 +
  (5230 + 55*u)*z^10 +
  (1076 + 11*u)*z^11 +
  (100 + 1*u)*z^12
