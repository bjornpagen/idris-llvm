// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

use std::collections::VecDeque;

#[derive(Clone, Copy)]
enum Colour {
    Blue,
    Red,
    Yellow,
}
use Colour::*;

impl Colour {
    fn name(self) -> &'static str {
        ["blue", "red", "yellow"][self as usize]
    }

    fn complement(self, other: Self) -> Self {
        const MIX: [[Colour; 3]; 3] = [
            [Blue, Yellow, Red],
            [Yellow, Red, Blue],
            [Red, Blue, Yellow],
        ];
        MIX[self as usize][other as usize]
    }
}

struct Creature {
    colour: Colour,
    meetings: usize,
    self_meetings: usize,
}

fn spell(n: usize) {
    const DIGITS: [&str; 10] = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine",
    ];
    for digit in n.to_string().bytes() {
        print!(" {}", DIGITS[(digit - b'0') as usize]);
    }
    println!();
}

fn game<const N: usize>(n: usize, colours: [Colour; N]) {
    let mut creatures = colours.map(|colour| {
        print!(" {}", colour.name());
        Creature {
            colour,
            meetings: 0,
            self_meetings: 0,
        }
    });
    println!();
    let mut ready: VecDeque<_> = (0..N).collect();
    for _ in 0..n {
        let first = ready.pop_front().unwrap();
        let second = ready.pop_front().unwrap();
        let colour = creatures[first].colour.complement(creatures[second].colour);
        // The waiter goes back on the run queue first.
        for i in [first, second] {
            let creature = &mut creatures[i];
            creature.colour = colour;
            creature.meetings += 1;
            creature.self_meetings += usize::from(first == second);
            ready.push_back(i);
        }
    }
    let mut total = 0;
    for creature in creatures {
        print!("{}", creature.meetings);
        spell(creature.self_meetings);
        total += creature.meetings;
    }
    spell(total);
    println!();
}

fn main() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let n = input.trim().parse().unwrap();
    let colours = [Blue, Red, Yellow];
    for a in colours {
        for b in colours {
            println!("{} + {} -> {}", a.name(), b.name(), a.complement(b).name());
        }
    }
    println!();
    game(n, colours);
    game(
        n,
        [Blue, Red, Yellow, Red, Yellow, Blue, Red, Yellow, Red, Blue],
    );
}
