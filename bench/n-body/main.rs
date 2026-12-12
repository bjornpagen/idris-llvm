// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#![feature(portable_simd)]
use std::{
    f64::consts::PI,
    io,
    simd::{StdFloat, f64x2},
};

const SOLAR_MASS: f64 = 4. * PI * PI;
const YEAR: f64 = 365.24;
const PAIRS: [(usize, usize); 10] = [
    (0, 1),
    (0, 2),
    (0, 3),
    (0, 4),
    (1, 2),
    (1, 3),
    (1, 4),
    (2, 3),
    (2, 4),
    (3, 4),
];
type Axis = [f64; 5];

fn energy(pos: &[Axis; 3], vel: &[Axis; 3], mass: &Axis) -> f64 {
    let [x, y, z] = pos;
    let [vx, vy, vz] = vel;
    let mut e = 0.;
    for i in 0..5 {
        e += 0.5 * mass[i] * (vx[i] * vx[i] + vy[i] * vy[i] + vz[i] * vz[i]);
    }
    for (i, j) in PAIRS {
        let (dx, dy, dz) = (x[i] - x[j], y[i] - y[j], z[i] - z[j]);
        e -= mass[i] * mass[j] / (dx * dx + dy * dy + dz * dz).sqrt();
    }
    e
}

#[inline(always)]
fn advance(pos: &mut [Axis; 3], vel: &mut [Axis; 3], mass: &Axis) {
    // Evaluate two distances together. Accumulate the updates in pair
    // order, since the two lanes can refer to the same body.
    for [(a, b), (c, d)] in PAIRS.as_chunks::<2>().0.iter().copied() {
        let [dx, dy, dz] = pos
            .each_ref()
            .map(|p| f64x2::from_array([p[a] - p[b], p[c] - p[d]]));
        let r2 = dx * dx + dy * dy + dz * dz;
        let mag = f64x2::splat(0.01) / (r2 * r2.sqrt());
        let mi = f64x2::from_array([mass[a], mass[c]]) * mag;
        let mj = f64x2::from_array([mass[b], mass[d]]) * mag;
        for (v, delta) in vel.iter_mut().zip([dx, dy, dz]) {
            let outward = delta * mi;
            let inward = delta * mj;
            v[a] -= inward[0];
            v[b] += outward[0];
            v[c] -= inward[1];
            v[d] += outward[1];
        }
    }
    for (p, v) in pos.iter_mut().zip(vel) {
        for i in 0..5 {
            p[i] += 0.01 * v[i];
        }
    }
}

fn main() {
    let mut input = String::new();
    io::stdin().read_line(&mut input).unwrap();
    let steps: usize = input.trim().parse().unwrap();
    let mut pos = [
        [
            0.,
            4.84143144246472090e+00,
            8.34336671824457987e+00,
            1.28943695621391310e+01,
            1.53796971148509165e+01,
        ],
        [
            0.,
            -1.16032004402742839e+00,
            4.12479856412430479e+00,
            -1.51111514016986312e+01,
            -2.59193146099879641e+01,
        ],
        [
            0.,
            -1.03622044471123109e-01,
            -4.03523417114321381e-01,
            -2.23307578892655734e-01,
            1.79258772950371181e-01,
        ],
    ];
    let mut vel = [
        [
            0.,
            1.66007664274403694e-03,
            -2.76742510726862411e-03,
            2.96460137564761618e-03,
            2.68067772490389322e-03,
        ],
        [
            0.,
            7.69901118419740425e-03,
            4.99852801234917238e-03,
            2.37847173959480950e-03,
            1.62824170038242295e-03,
        ],
        [
            0.,
            -6.90460016972063023e-05,
            2.30417297573763929e-05,
            -2.96589568540237556e-05,
            -9.51592254519715870e-05,
        ],
    ]
    .map(|row| row.map(|v| v * YEAR));
    let mass = [
        1.,
        9.54791938424326609e-04,
        2.85885980666130812e-04,
        4.36624404335156298e-05,
        5.15138902046611451e-05,
    ]
    .map(|m| m * SOLAR_MASS);
    for v in &mut vel {
        let momentum = (0..5).map(|i| v[i] * mass[i]).sum::<f64>();
        v[0] = -momentum / SOLAR_MASS;
    }
    println!("{:.9}", energy(&pos, &vel, &mass));
    for _ in 0..steps {
        advance(&mut pos, &mut vel, &mass);
    }
    println!("{:.9}", energy(&pos, &vel, &mass));
}
