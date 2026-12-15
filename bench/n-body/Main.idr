-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- n-body (the Benchmarks Game): five planets integrated with the symplectic
-- Euler method. Planetary masses are top-level constants and all 30 mutable
-- position/velocity components stay unboxed in scalar arguments across the
-- tail-recursive advance loop (zero heap allocation per time step).

import Prelude
import Data.List

solarMass : Double
solarMass = 4.0 * pi * pi

daysPerYear : Double
daysPerYear = 365.24

m0 : Double; m0 = solarMass
m1 : Double; m1 = 9.54791938424326609e-04 * solarMass
m2 : Double; m2 = 2.85885980666130812e-04 * solarMass
m3 : Double; m3 = 4.36624404335156298e-05 * solarMass
m4 : Double; m4 = 5.15138902046611451e-05 * solarMass

record State where
  constructor MkState
  x0, y0, z0, vx0, vy0, vz0 : Double
  x1, y1, z1, vx1, vy1, vz1 : Double
  x2, y2, z2, vx2, vy2, vz2 : Double
  x3, y3, z3, vx3, vy3, vz3 : Double
  x4, y4, z4, vx4, vy4, vz4 : Double

advanceLoop : Int ->
  Double -> Double -> Double -> Double -> Double -> Double ->
  Double -> Double -> Double -> Double -> Double -> Double ->
  Double -> Double -> Double -> Double -> Double -> Double ->
  Double -> Double -> Double -> Double -> Double -> Double ->
  Double -> Double -> Double -> Double -> Double -> Double ->
  State
advanceLoop 0 x0 y0 z0 vx0 vy0 vz0 x1 y1 z1 vx1 vy1 vz1 x2 y2 z2 vx2 vy2 vz2 x3 y3 z3 vx3 vy3 vz3 x4 y4 z4 vx4 vy4 vz4 =
  MkState x0 y0 z0 vx0 vy0 vz0 x1 y1 z1 vx1 vy1 vz1 x2 y2 z2 vx2 vy2 vz2 x3 y3 z3 vx3 vy3 vz3 x4 y4 z4 vx4 vy4 vz4
advanceLoop k x0 y0 z0 vx0 vy0 vz0 x1 y1 z1 vx1 vy1 vz1 x2 y2 z2 vx2 vy2 vz2 x3 y3 z3 vx3 vy3 vz3 x4 y4 z4 vx4 vy4 vz4 =
  let dx01 = x0 - x1; dy01 = y0 - y1; dz01 = z0 - z1
      d201 = dx01 * dx01 + dy01 * dy01 + dz01 * dz01
      mag01 = 0.01 / (d201 * sqrt d201)
      f01a = m0 * mag01; f01b = m1 * mag01
      vx0_1 = vx0 - dx01 * f01b; vy0_1 = vy0 - dy01 * f01b; vz0_1 = vz0 - dz01 * f01b
      vx1_1 = vx1 + dx01 * f01a; vy1_1 = vy1 + dy01 * f01a; vz1_1 = vz1 + dz01 * f01a

      dx02 = x0 - x2; dy02 = y0 - y2; dz02 = z0 - z2
      d202 = dx02 * dx02 + dy02 * dy02 + dz02 * dz02
      mag02 = 0.01 / (d202 * sqrt d202)
      f02a = m0 * mag02; f02b = m2 * mag02
      vx0_2 = vx0_1 - dx02 * f02b; vy0_2 = vy0_1 - dy02 * f02b; vz0_2 = vz0_1 - dz02 * f02b
      vx2_1 = vx2 + dx02 * f02a; vy2_1 = vy2 + dy02 * f02a; vz2_1 = vz2 + dz02 * f02a

      dx03 = x0 - x3; dy03 = y0 - y3; dz03 = z0 - z3
      d203 = dx03 * dx03 + dy03 * dy03 + dz03 * dz03
      mag03 = 0.01 / (d203 * sqrt d203)
      f03a = m0 * mag03; f03b = m3 * mag03
      vx0_3 = vx0_2 - dx03 * f03b; vy0_3 = vy0_2 - dy03 * f03b; vz0_3 = vz0_2 - dz03 * f03b
      vx3_1 = vx3 + dx03 * f03a; vy3_1 = vy3 + dy03 * f03a; vz3_1 = vz3 + dz03 * f03a

      dx04 = x0 - x4; dy04 = y0 - y4; dz04 = z0 - z4
      d204 = dx04 * dx04 + dy04 * dy04 + dz04 * dz04
      mag04 = 0.01 / (d204 * sqrt d204)
      f04a = m0 * mag04; f04b = m4 * mag04
      vx0_4 = vx0_3 - dx04 * f04b; vy0_4 = vy0_3 - dy04 * f04b; vz0_4 = vz0_3 - dz04 * f04b
      vx4_1 = vx4 + dx04 * f04a; vy4_1 = vy4 + dy04 * f04a; vz4_1 = vz4 + dz04 * f04a

      dx12 = x1 - x2; dy12 = y1 - y2; dz12 = z1 - z2
      d212 = dx12 * dx12 + dy12 * dy12 + dz12 * dz12
      mag12 = 0.01 / (d212 * sqrt d212)
      f12a = m1 * mag12; f12b = m2 * mag12
      vx1_2 = vx1_1 - dx12 * f12b; vy1_2 = vy1_1 - dy12 * f12b; vz1_2 = vz1_1 - dz12 * f12b
      vx2_2 = vx2_1 + dx12 * f12a; vy2_2 = vy2_1 + dy12 * f12a; vz2_2 = vz2_1 + dz12 * f12a

      dx13 = x1 - x3; dy13 = y1 - y3; dz13 = z1 - z3
      d213 = dx13 * dx13 + dy13 * dy13 + dz13 * dz13
      mag13 = 0.01 / (d213 * sqrt d213)
      f13a = m1 * mag13; f13b = m3 * mag13
      vx1_3 = vx1_2 - dx13 * f13b; vy1_3 = vy1_2 - dy13 * f13b; vz1_3 = vz1_2 - dz13 * f13b
      vx3_2 = vx3_1 + dx13 * f13a; vy3_2 = vy3_1 + dy13 * f13a; vz3_2 = vz3_1 + dz13 * f13a

      dx14 = x1 - x4; dy14 = y1 - y4; dz14 = z1 - z4
      d214 = dx14 * dx14 + dy14 * dy14 + dz14 * dz14
      mag14 = 0.01 / (d214 * sqrt d214)
      f14a = m1 * mag14; f14b = m4 * mag14
      vx1_4 = vx1_3 - dx14 * f14b; vy1_4 = vy1_3 - dy14 * f14b; vz1_4 = vz1_3 - dz14 * f14b
      vx4_2 = vx4_1 + dx14 * f14a; vy4_2 = vy4_1 + dy14 * f14a; vz4_2 = vz4_1 + dz14 * f14a

      dx23 = x2 - x3; dy23 = y2 - y3; dz23 = z2 - z3
      d223 = dx23 * dx23 + dy23 * dy23 + dz23 * dz23
      mag23 = 0.01 / (d223 * sqrt d223)
      f23a = m2 * mag23; f23b = m3 * mag23
      vx2_3 = vx2_2 - dx23 * f23b; vy2_3 = vy2_2 - dy23 * f23b; vz2_3 = vz2_2 - dz23 * f23b
      vx3_3 = vx3_2 + dx23 * f23a; vy3_3 = vy3_2 + dy23 * f23a; vz3_3 = vz3_2 + dz23 * f23a

      dx24 = x2 - x4; dy24 = y2 - y4; dz24 = z2 - z4
      d224 = dx24 * dx24 + dy24 * dy24 + dz24 * dz24
      mag24 = 0.01 / (d224 * sqrt d224)
      f24a = m2 * mag24; f24b = m4 * mag24
      vx2_4 = vx2_3 - dx24 * f24b; vy2_4 = vy2_3 - dy24 * f24b; vz2_4 = vz2_3 - dz24 * f24b
      vx4_3 = vx4_2 + dx24 * f24a; vy4_3 = vy4_2 + dy24 * f24a; vz4_3 = vz4_2 + dz24 * f24a

      dx34 = x3 - x4; dy34 = y3 - y4; dz34 = z3 - z4
      d234 = dx34 * dx34 + dy34 * dy34 + dz34 * dz34
      mag34 = 0.01 / (d234 * sqrt d234)
      f34a = m3 * mag34; f34b = m4 * mag34
      vx3_4 = vx3_3 - dx34 * f34b; vy3_4 = vy3_3 - dy34 * f34b; vz3_4 = vz3_3 - dz34 * f34b
      vx4_4 = vx4_3 + dx34 * f34a; vy4_4 = vy4_3 + dy34 * f34a; vz4_4 = vz4_3 + dz34 * f34a
  in advanceLoop (k - 1)
       (x0 + 0.01 * vx0_4) (y0 + 0.01 * vy0_4) (z0 + 0.01 * vz0_4) vx0_4 vy0_4 vz0_4
       (x1 + 0.01 * vx1_4) (y1 + 0.01 * vy1_4) (z1 + 0.01 * vz1_4) vx1_4 vy1_4 vz1_4
       (x2 + 0.01 * vx2_4) (y2 + 0.01 * vy2_4) (z2 + 0.01 * vz2_4) vx2_4 vy2_4 vz2_4
       (x3 + 0.01 * vx3_4) (y3 + 0.01 * vy3_4) (z3 + 0.01 * vz3_4) vx3_4 vy3_4 vz3_4
       (x4 + 0.01 * vx4_4) (y4 + 0.01 * vy4_4) (z4 + 0.01 * vz4_4) vx4_4 vy4_4 vz4_4

pot : Double -> Double -> Double -> Double -> Double -> Double -> Double -> Double -> Double
pot x1 y1 z1 ma x2 y2 z2 mb =
  let dx = x1 - x2; dy = y1 - y2; dz = z1 - z2
  in ma * mb / sqrt (dx * dx + dy * dy + dz * dz)

kin : Double -> Double -> Double -> Double -> Double
kin vx vy vz m = 0.5 * m * (vx * vx + vy * vy + vz * vz)

energy : State -> Double
energy s =
  kin s.vx0 s.vy0 s.vz0 m0 + kin s.vx1 s.vy1 s.vz1 m1 + kin s.vx2 s.vy2 s.vz2 m2
  + kin s.vx3 s.vy3 s.vz3 m3 + kin s.vx4 s.vy4 s.vz4 m4
  - pot s.x0 s.y0 s.z0 m0 s.x1 s.y1 s.z1 m1
  - pot s.x0 s.y0 s.z0 m0 s.x2 s.y2 s.z2 m2
  - pot s.x0 s.y0 s.z0 m0 s.x3 s.y3 s.z3 m3
  - pot s.x0 s.y0 s.z0 m0 s.x4 s.y4 s.z4 m4
  - pot s.x1 s.y1 s.z1 m1 s.x2 s.y2 s.z2 m2
  - pot s.x1 s.y1 s.z1 m1 s.x3 s.y3 s.z3 m3
  - pot s.x1 s.y1 s.z1 m1 s.x4 s.y4 s.z4 m4
  - pot s.x2 s.y2 s.z2 m2 s.x3 s.y3 s.z3 m3
  - pot s.x2 s.y2 s.z2 m2 s.x4 s.y4 s.z4 m4
  - pot s.x3 s.y3 s.z3 m3 s.x4 s.y4 s.z4 m4

initialState : State
initialState =
  let vx1 = 1.66007664274403694e-03 * daysPerYear
      vy1 = 7.69901118419740425e-03 * daysPerYear
      vz1 = (-6.90460016972063023e-05) * daysPerYear
      vx2 = (-2.76742510726862411e-03) * daysPerYear
      vy2 = 4.99852801234917238e-03 * daysPerYear
      vz2 = 2.30417297573763929e-05 * daysPerYear
      vx3 = 2.96460137564761618e-03 * daysPerYear
      vy3 = 2.37847173959480950e-03 * daysPerYear
      vz3 = (-2.96589568540237556e-05) * daysPerYear
      vx4 = 2.68067772490389322e-03 * daysPerYear
      vy4 = 1.62824170038242295e-03 * daysPerYear
      vz4 = (-9.51592254519715870e-05) * daysPerYear
      px = vx1 * m1 + vx2 * m2 + vx3 * m3 + vx4 * m4
      py = vy1 * m1 + vy2 * m2 + vy3 * m3 + vy4 * m4
      pz = vz1 * m1 + vz2 * m2 + vz3 * m3 + vz4 * m4
  in MkState
       0.0 0.0 0.0 (negate px / solarMass) (negate py / solarMass) (negate pz / solarMass)
       4.84143144246472090e+00 (-1.16032004402742839e+00) (-1.03622044471123109e-01) vx1 vy1 vz1
       8.34336671824457987e+00 4.12479856412430479e+00 (-4.03523417114321381e-01) vx2 vy2 vz2
       1.28943695621391310e+01 (-1.51111514016986312e+01) (-2.23307578892655734e-01) vx3 vy3 vz3
       1.53796971148509165e+01 (-2.59193146099879641e+01) 1.79258772950371181e-01 vx4 vy4 vz4

fixed : Nat -> Double -> String
fixed d x =
  let neg = x < 0.0
      ax : Double = if neg then negate x else x
      scale = cast {to = Int} (pow 10.0 (cast d))
      s = cast {to = Int} (ax * cast scale + 0.5)
      frac = show (s `mod` scale)
      body = show (s `div` scale) ++ "." ++ pack (replicate (minus d (length frac)) '0') ++ frac
  in if neg then "-" ++ body else body

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  n <- readInt
  let s0 = initialState
  putStrLn (fixed 9 (energy s0))
  let s1 = advanceLoop n s0.x0 s0.y0 s0.z0 s0.vx0 s0.vy0 s0.vz0
                         s0.x1 s0.y1 s0.z1 s0.vx1 s0.vy1 s0.vz1
                         s0.x2 s0.y2 s0.z2 s0.vx2 s0.vy2 s0.vz2
                         s0.x3 s0.y3 s0.z3 s0.vx3 s0.vy3 s0.vz3
                         s0.x4 s0.y4 s0.z4 s0.vx4 s0.vy4 s0.vz4
  putStrLn (fixed 9 (energy s1))
