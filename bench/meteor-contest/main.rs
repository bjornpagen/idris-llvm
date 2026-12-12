// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

const PIECES: [[usize; 4]; 10] = [
    [0, 0, 0, 2],
    [2, 0, 10, 0],
    [0, 0, 2, 4],
    [0, 0, 4, 2],
    [2, 0, 10, 3],
    [0, 0, 4, 0],
    [0, 2, 2, 10],
    [0, 2, 2, 6],
    [0, 2, 0, 0],
    [0, 0, 0, 4],
];
const STEPS: [(i32, i32); 12] = [
    (1, 0),
    (1, 1),
    (0, 1),
    (-1, 2),
    (-1, 1),
    (-2, 1),
    (-1, 0),
    (-1, -1),
    (0, -1),
    (1, -2),
    (1, -1),
    (2, -1),
];

type Placements = [Vec<u64>; 50];
type Board = [u8; 50];

fn place(path: [usize; 4], start: i32) -> Option<u64> {
    let mut q = start % 5 - start / 10;
    let mut r = start / 5;
    let mut mask = 1 << start;
    for d in path {
        let (dq, dr) = STEPS[d];
        q += dq;
        r += dr;
        let c = q + r / 2;
        if !(0..10).contains(&r) || !(0..5).contains(&c) {
            return None;
        }
        mask |= 1 << (5 * r + c);
    }
    Some(mask)
}

fn placements() -> Placements {
    let mut by_cell: Placements = std::array::from_fn(|_| Vec::new());
    for (piece, path) in PIECES.into_iter().enumerate() {
        for flip in [false, true] {
            for rotation in 0..6 {
                let steps = path.map(|d| ((if flip { 12 - d } else { d }) + 2 * rotation) % 12);
                for start in 0..50 {
                    if let Some(mask) = place(steps, start) {
                        // Bits 50..60 record piece use, so one intersection
                        // detects both repeated pieces and occupied cells.
                        by_cell[mask.trailing_zeros() as usize].push(mask | (1 << (50 + piece)));
                    }
                }
            }
        }
    }
    by_cell
}

struct Search {
    limit: usize,
    found: usize,
    chosen: [u64; 10],
    smallest: Board,
    largest: Board,
}

impl Search {
    fn record(&mut self) {
        let mut board = [0; 50];
        for (p, mask) in self.chosen.iter().enumerate() {
            for (cell, digit) in board.iter_mut().enumerate() {
                if mask & (1 << cell) != 0 {
                    *digit = p as u8;
                }
            }
        }
        self.smallest = self.smallest.min(board);
        self.largest = self.largest.max(board);
        self.found += 1;
    }

    fn solve(&mut self, placements: &Placements, occupied: u64) {
        let cell = occupied.trailing_ones() as usize;
        if cell >= 50 {
            self.record();
            return;
        }
        for &mask in &placements[cell] {
            if self.found >= self.limit {
                break;
            }
            if mask & occupied != 0 {
                continue;
            }
            let piece = (mask >> 50).trailing_zeros() as usize;
            self.chosen[piece] = mask;
            self.solve(placements, occupied | mask);
        }
    }
}

fn pretty(board: Board) {
    for (i, row) in board.chunks_exact(5).enumerate() {
        if i % 2 == 1 {
            print!(" ");
        }
        for cell in row {
            print!("{cell} ");
        }
        println!();
    }
    println!();
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut search = Search {
        limit: input.trim().parse().unwrap(),
        found: 0,
        chosen: [0; 10],
        smallest: [9; 50],
        largest: [0; 50],
    };
    search.solve(&placements(), 0);
    println!("{} solutions found\n", search.found);
    if search.found != 0 {
        pretty(search.smallest);
        pretty(search.largest);
    }
}
