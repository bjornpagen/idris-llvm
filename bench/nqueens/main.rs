// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

// Each level is a contiguous run of solution heads. The tail index shares
// the preceding queens across all legal extensions of a solution.
struct Queen {
    column: u32,
    tail: u32,
}

fn safe(board: &[Queen], mut head: u32, column: u32) -> bool {
    let mut distance = 1;
    while head != 0 {
        let queen = &board[head as usize];
        let delta = queen.column.abs_diff(column);
        if delta == 0 || delta == distance {
            return false;
        }
        distance += 1;
        head = queen.tail;
    }
    true
}

fn solutions(n: u32) -> usize {
    let mut board = vec![Queen { column: 0, tail: 0 }];
    let mut start = 0;
    for _ in 0..n {
        let end = u32::try_from(board.len()).unwrap();
        // Cons puts the most recently generated solution first.
        for tail in (start..end).rev() {
            for column in (1..=n).rev() {
                if safe(&board, tail, column) {
                    board.push(Queen { column, tail });
                }
            }
        }
        start = end;
    }
    board.len() - start as usize
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    println!("{}", solutions(input.trim().parse().unwrap()));
}
