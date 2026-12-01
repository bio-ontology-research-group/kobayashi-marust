//! Differential tests of `flatcore` against naive reachability.

use crate::flatcore::{flat_common_reach, flat_reach_row};

fn lcg(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state >> 33
}

fn naive_reach(graph: &[Vec<u32>], source: usize) -> Vec<bool> {
    // reach[v]: v reachable from source in one or more steps
    let n = graph.len();
    let mut reach = vec![false; n];
    let mut frontier: Vec<u32> = graph[source].clone();
    while let Some(v) = frontier.pop() {
        if !reach[v as usize] {
            reach[v as usize] = true;
            frontier.extend(graph[v as usize].iter().copied());
        }
    }
    reach
}

fn random_graph(state: &mut u64, n: usize, edges: usize) -> Vec<Vec<u32>> {
    let mut graph = vec![Vec::new(); n];
    for _ in 0..edges {
        let a = (lcg(state) % n as u64) as usize;
        let b = (lcg(state) % n as u64) as u32;
        graph[a].push(b);
    }
    graph
}

#[test]
fn flat_reach_row_matches_naive_reachability_across_generation_wrap() {
    let mut state = 7u64;
    for round in 0..300 {
        let n = 1 + (lcg(&mut state) % 12) as usize;
        let edges = (lcg(&mut state) % 30) as usize;
        let graph = random_graph(&mut state, n, edges);
        let mut seen = vec![0u32; n];
        // start near the top so the counter wraps inside the loop
        let mut generation = if round % 2 == 0 { u32::MAX - 3 } else { 0 };
        if generation != 0 {
            seen.iter_mut().for_each(|m| *m = generation);
        }
        let mut stack = vec![99; (round % 5) as usize];
        let mut out = vec![77; (round % 7) as usize];
        for source in 0..n {
            let (next, k) =
                flat_reach_row(&graph, source as u32, &mut seen, generation, &mut stack, &mut out);
            generation = next;
            let mut got = out[..k].to_vec();
            got.sort_unstable();
            let reach = naive_reach(&graph, source);
            let want: Vec<u32> = (0..n as u32)
                .filter(|&v| v as usize != source && reach[v as usize])
                .collect();
            assert_eq!(got, want, "round {round} source {source}");
        }
    }
}

#[test]
fn flat_common_reach_matches_naive_common_descendant() {
    let mut state = 11u64;
    for _ in 0..300 {
        let n = 1 + (lcg(&mut state) % 10) as usize;
        let edges = (lcg(&mut state) % 20) as usize;
        let graph = random_graph(&mut state, n, edges);
        let (mut seen_a, mut seen_b) = (vec![0u32; n], vec![0u32; n]);
        let (mut ga, mut gb) = (0u32, 0u32);
        let (mut stack, mut out) = (Vec::new(), Vec::new());
        for a in 0..n {
            for b in 0..n {
                let (na, nb, got) = flat_common_reach(
                    &graph, a as u32, b as u32, &mut seen_a, ga, &mut seen_b, gb, &mut stack,
                    &mut out,
                );
                ga = na;
                gb = nb;
                let (ra, rb) = (naive_reach(&graph, a), naive_reach(&graph, b));
                let want = (0..n).any(|x| (x == a || ra[x]) && (x == b || rb[x]));
                assert_eq!(got, want);
            }
        }
    }
}
