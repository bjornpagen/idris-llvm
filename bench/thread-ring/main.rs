// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

struct Thread {
    name: usize,
    mailbox: Option<u64>,
}

fn main() {
    const SIZE: usize = 503;
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut ring: [Thread; SIZE] = std::array::from_fn(|i| Thread {
        name: i + 1,
        mailbox: None,
    });
    ring[0].mailbox = Some(input.trim().parse().unwrap());

    // One scheduler visits the mailboxes in ring order.
    let mut i = 0;
    loop {
        let next = (i + 1) % SIZE;
        if let Some(token) = ring[i].mailbox.take() {
            if token == 0 {
                println!("{}", ring[i].name);
                return;
            }
            ring[next].mailbox = Some(token - 1);
        }
        i = next;
    }
}
