import itertools
import json
from pathlib import Path
import re
import unittest


SITE = Path(__file__).resolve().parents[1] / "_site"


class SiteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = json.loads((SITE / "catalog.json").read_text())

    def test_pages_embed_export(self):
        html = (SITE / "targets.html").read_text()
        self.assertEqual((SITE / "index.html").read_text(), html)
        raw = re.search(r'<div hidden id="data">(.*?)</div>', html, re.S)
        self.assertIsNotNone(raw)
        self.assertNotRegex(raw.group(1), r"[<&]")
        self.assertEqual(json.loads(raw.group(1)), self.db)
        self.assertIn("connect-src 'none'", html)

    def test_pdf_navigation(self):
        by_id = {r["id"]: r for r in self.db["targets"]}
        self.assertEqual(int(by_id["ex-1.1.3"]["page"]) + self.db["pdfOffset"], 19)

    def test_distinct_script_functions(self):
        html = (SITE / "targets.html").read_text()
        functions = re.findall(r"^(?:async )?function (\w+)\(", html, re.M)
        self.assertIn("diagonalPanel", functions)
        self.assertCountEqual(functions, set(functions))

    def test_four_color_bridge(self):
        rows = {r["id"]: r for r in self.db["targets"]}
        for key, proof in [("text-6.3-four", "four"), ("text-6.3-four", "face_coloring"),
                           ("text-6.3-four", "points"), ("text-6.3-edges", "cubic"),
                           ("text-6.3-edges", "three_connected"), ("text-6.3-nocounter", "fifth"),
                           ("text-6.4-planefour", "plane_flow")]:
            name = "Xu.UGraph.MapFour." + proof
            self.assertEqual(rows[key]["state"], "proved")
            self.assertIn(name, rows[key]["declarations"].split())
            decl = self.db["declarations"][name]
            self.assertCountEqual(decl["axioms"], ["propext", "Quot.sound", "Classical.choice"])
            self.assertEqual(decl["path"], "XuGraph/Chapter06/FourColorTheorem.lean")
        html = (SITE / "targets.html").read_text(encoding="utf-8")
        self.assertIn("vendor/README.md", html)
        self.assertIn("20fa34599f5189dd569d96dd22f306c94ab1c446/FourColor/FourColorThm.lean#L49", html)

    def test_list_coloring(self):
        a = self.db["listPens"]
        p = a["pairs"]
        self.assertEqual(p[2:], [list(t) for t in itertools.product(*p[:2])])
        self.assertEqual(len(a["cases"]), 9)
        for c, (x, y) in zip(a["cases"], itertools.product(p[0]+[5], p[1]+[5]), strict=True):
            self.assertEqual(c[:2], [x, y])
            for i, row in enumerate(p[2:], 2):
                self.assertEqual(c[i], next(z for z in row+[5] if z != x and z != y))
        pens, chosen, order = a["pens"], a["chosen"], a["rank"]
        self.assertEqual(len(pens), 9)
        for i, row in enumerate(pens):
            self.assertEqual(len(set(row)), 3)
            self.assertIn(chosen[i], row)
            self.assertEqual(order[i], (i//3+i%3)%3+1)
            for j in range(i):
                if i//3 == j//3 or i%3 == j%3:
                    self.assertNotEqual(chosen[i], chosen[j])
        for color, count in enumerate([3, 2, 1, 2, 1], 1):
            match = [i for i, c in enumerate(chosen) if c == color]
            self.assertEqual(len(match), count)
            for i, row in enumerate(pens):
                if color in row and chosen[i] > color:
                    self.assertTrue(any(i//3 == j//3 and order[j] < order[i] or
                                        i%3 == j%3 and order[j] > order[i] for j in match))

    def test_labelled_atlas(self):
        cards = self.db["atlas"]["cards"]
        for n in range(1, 7):
            pairs = list(itertools.combinations(range(n), 2))
            addr = {(i, j): 1 << k for k, (i, j) in enumerate(pairs)}
            addr.update({(j, i): a for (i, j), a in list(addr.items())})
            seen = set()
            for card in cards:
                if card["key"][0] != n:
                    continue
                edges = [(i, j) for i, j in pairs if card["table"][i][j]]
                orbit = {sum(addr[p[i], p[j]] for i, j in edges)
                         for p in itertools.permutations(range(n))}
                self.assertTrue(seen.isdisjoint(orbit))
                seen.update(orbit)

            def connected(mask):
                reach = {0}
                for _ in range(n-1):
                    for (i, j) in pairs:
                        if mask & addr[i, j] and (i in reach or j in reach):
                            reach.update((i, j))
                return len(reach) == n
            self.assertEqual(seen, {a for a in range(1 << len(pairs)) if connected(a)})

    def test_connected_edge_atlas(self):
        from collections import Counter
        cards, plane = self.db["atlas"]["cards"], self.db["atlas"]["plane"]
        self.assertEqual(len(cards), 143)
        self.assertEqual(len({tuple(c["key"]) for c in cards}), len(cards))
        self.assertEqual(Counter(c["key"][0] for c in cards),
                         {1: 1, 2: 1, 3: 2, 4: 6, 5: 21, 6: 112})
        self.assertEqual(Counter(c["key"][0] for c in cards if c["k"] > c["d"]),
                         {3: 1, 5: 4, 6: 3})
        for card in cards:
            n, key = card["key"]
            a = card["table"]
            self.assertEqual(len(a), n)
            self.assertEqual([a[i][i] for i in range(n)], [0]*n)
            self.assertTrue(all(len(r) == n for r in a))
            nbr = [{j for j, c in enumerate(row) if c} for row in a]
            self.assertTrue(all(nbr[i] & set(range(i)) for i in range(1, n)))
            self.assertEqual(max(map(len, nbr)), card["d"])
            self.assertEqual({c for row in a for c in row if c}, set(range(1, card["k"]+1)))
            self.assertEqual(key, sum((1+len(r)+len(nbr[j])+2*len(r & nbr[j]))**2
                                      for r in nbr for j in r))
            for i, row in enumerate(a):
                self.assertEqual(row, [r[i] for r in a])
                self.assertEqual(len(set(row)-{0}), len(nbr[i]))
            if card["k"] != card["d"]:
                self.assertEqual(card["k"], card["d"]+1)
                b = n if n % 2 else n-1
                self.assertGreater(sum(bool(a[i][j]) for i, j in itertools.combinations(range(b), 2)),
                                   card["d"] * (b//2))
        self.assertEqual(len(plane), 4)
        for d, data in enumerate(plane, 2):
            n, edges = len(data["points"]), data["edges"]
            self.assertEqual(len(edges), d*(n//2)+1)
            for i in range(n):
                pens = [c for x, y, c in edges if i in (x, y)]
                self.assertEqual(len(set(pens)), len(pens))
                self.assertLessEqual(len(pens), d)
            self.assertEqual({c for _, _, c in edges}, set(range(1, d+2)))

    def test_maximum_degree_gap(self):
        graphs = self.db["race"]
        self.assertEqual(len(graphs), 2)
        for mode, rows in enumerate(graphs):
            self.assertEqual(len(rows), 4)
            base = rows[0]["links"]
            self.assertEqual(len(base), 3 if mode else 10)
            for step, row in enumerate(rows):
                edges = row["links"]
                self.assertEqual(edges[:len(base)], base)
                self.assertEqual(len(set(tuple(sorted(e)) for e in edges)), len(base)+2*step)
                self.assertTrue(all(x == 0 and y != x for x, y in edges[len(base):]))
                degree = [sum(i in pair for pair in edges) for i in range(10)]
                self.assertEqual(row["degree"], degree)
                self.assertEqual(degree[0], 2+2*step)
                self.assertEqual(degree[0]-max(degree[1:]), 2*step-int(not mode and step > 0))

    def test_tait_cube(self):
        data = self.db["tait"]
        edges, table = data["edges"], data["samples"]
        self.assertEqual(len(data["points"]), 8)
        self.assertEqual(len(edges), 12)
        self.assertEqual(len(table), 24)
        expected = {(0, *p) for p in itertools.product(range(4), repeat=5)
                    if all((0, *p)[i] != (0, *p)[j] for _, _, i, j in edges)}
        self.assertEqual({tuple(c["faces"]) for c in table}, expected)
        self.assertEqual(len({tuple(c["lines"]) for c in table}), 24)
        self.assertEqual(next(c["lines"] for c in table if c["faces"] == data["text"]),
                         [1, 3, 1, 3] * 2 + [2] * 4)
        for row in table:
            faces, lines = row["faces"], row["lines"]
            self.assertEqual([faces[u] ^ faces[v] for _, _, u, v in edges], lines)
            for i in range(8):
                self.assertEqual(sorted(c for (x, y, _, _), c in zip(edges, lines, strict=True)
                                        if i in (x, y)), [1, 2, 3])

    def test_kempe_obstructions(self):
        cases = self.db["audit"]
        self.assertEqual([len(c["edges"]) for c in cases], [20, 69, 21])
        for case in cases:
            edges = case["edges"]
            u = case["center"]
            a, b, d, r, s = ring = case["neighbors"]
            rows = case["rows"]
            self.assertEqual({v for e in edges if u in e for v in e} - {u}, set(ring))
            self.assertEqual([rows[0][x] for x in ring], [2, 1, 2, 4, 3])
            for i, (x, y, src, dest) in enumerate([(b, r, 0, 1), (b, s, 0, 2), (a, r, 0, 3),
                                                    (d, s, 0, 4), (d, s, 3, 5)]):
                color = rows[src]
                choices = {color[x], color[y]}
                comp = {x}
                while True:
                    expand = {v for e in edges if comp.intersection(e) for v in e if color[v] in choices}
                    if expand <= comp:
                        break
                    comp |= expand
                self.assertCountEqual(case["chains"][i], comp)
                nxt = rows[3].copy() if dest == 4 else color.copy()
                for z in comp:
                    nxt[z] = sum(choices) - color[z]
                self.assertEqual(nxt, rows[dest])
            self.assertTrue(set(case["chains"][2]).isdisjoint(case["chains"][3]))
            for j, row in enumerate(rows):
                self.assertEqual([i for i, (x, y) in enumerate(edges) if row[x] == row[y]],
                                 [case["conflict"]] if j == 4 else [])
                self.assertEqual(row[u], 2 if j == 6 else 0)
                available = {1, 2, 3, 4} - {row[x] for x in ring}
                if j <= 3 or j == 5 and len(row) == 25:
                    self.assertFalse(available)
                else:
                    self.assertIn(2, available)

    def test_rim_ink(self):
        colors = set(range(1, 5))
        tables = self.db["rimInk"]
        self.assertEqual([len(rows) for rows in tables], [12, 24, 84, 240])
        for n, rows in enumerate(tables, 2):
            expected = {seq for seq in itertools.product(colors, repeat=n)
                        if all(a != seq[i-1] for i, a in enumerate(seq))}
            self.assertEqual(expected, {tuple(r["rim"]) for r in rows})
            self.assertEqual(len(rows), len(expected))
            for r in rows:
                self.assertEqual(r["free"], sorted(colors.difference(r["rim"])))
        self.assertEqual([sum(not r["free"] for r in rows) for rows in tables], [0, 0, 24, 120])

    def test_ink_flow(self):
        d = self.db['inkFlow']

        def balances(edges, n, mod=0):
            result = [0] * n
            for a, b, z in edges:
                self.assertTrue(0 <= a < n and 0 <= b < n and a != b)
                result[a] += z
                result[b] -= z
            self.assertEqual([x % mod if mod else x for x in result], [0] * n)

        for tag, n, k in [('start', 4, 4), ('full', 4, 4), ('pet', 10, 5)]:
            edges = d[tag]
            self.assertEqual(len(edges) * 2, 3 * n)
            self.assertEqual(len({frozenset(e[:2]) for e in edges}), len(edges))
            self.assertTrue(all(0 < (abs(z) if tag == 'start' else z) < k for _, _, z in edges))
            balances(edges, n)
            for i in range(n):
                self.assertEqual(sum(i in e[:2] for e in edges), 3)
        self.assertEqual(d['full'], [[b,a,-f] if f < 0 else [a,b,f] for a,b,f in d['start']])
        for tag, k in [('unit',2), ('half',3)]:
            self.assertEqual(len(d[tag]), 6)
            self.assertTrue(all(abs(v) < k for v in d[tag]))
            balances([[a,b,z] for (a,b,_),z in zip(d['full'],d[tag])], 4)
        self.assertEqual(len(d['paint']), 6)
        for i, (_, _, f) in enumerate(d['full']):
            self.assertEqual(2*d['half'][i], f+d['unit'][i])
            self.assertEqual(d['paint'][i], {(1,1):1,(0,1):2,(1,0):3}[f%2,d['half'][i]%2])
        for i in range(4):
            self.assertEqual(sorted(c for e,c in zip(d['full'],d['paint']) if i in e[:2]), [1,2,3])
        s, t = d['binary'], d['ternary']
        self.assertEqual((len(s),len(t)),(15,15))
        self.assertTrue(all(x or y for x,y in zip(s,t)))
        for a,b,k in [(1,0,2),(0,1,3),(1,2,6),(3,1,6)]:
            z = [a*x+b*y for x,y in zip(s,t)]
            balances([[i,j,c] for (i,j,_),c in zip(d['pet'],z)],10)
            self.assertEqual(max(map(abs,z)),k-1)
            if k == 6:
                self.assertNotIn(0,z)
            if a == 1 and b == 2:
                self.assertGreater(min(z),0)
        self.assertEqual(len(d['points']), 18)
        self.assertEqual(len(d['arcs']), 27)
        self.assertEqual([e for e in d['arcs'] if not e[2]], [[8,17,0]])
        balances(d['arcs'], 18, 3)
        from collections import Counter
        faces = [[0,1,5,4],[1,8,2,6,5],[2,3,7,6],[3,0,4,7],[4,5,6,7]]
        faces += [[v+9 for v in p] for p in faces]
        faces += [[8,1,0,3,2,8,17,11,12,9,10,17]]
        counts = Counter(frozenset((a,b)) for p in faces for a,b in zip(p, p[1:]+p[:1]))
        self.assertEqual(counts, {frozenset(e[:2]):2 for e in d['arcs']})

    def test_petersen_and_cycle_groups(self):
        d = self.db["petAct"]
        rows = d["acts"]
        self.assertEqual(len(rows), 120)
        self.assertEqual({tuple(row["p"]) for row in rows}, set(itertools.permutations(range(5))))
        self.assertEqual(len({tuple(row["image"]) for row in rows}), 120)
        pairs = [set(pair) for pair in d["pairs"]]
        self.assertCountEqual(pairs, [set(s) for s in itertools.combinations(range(5), 2)])
        edges = {(i, (i + 1) % 5) for i in range(5)}
        edges.update((i, i + 5) for i in range(5))
        edges.update((i + 5, (i + 2) % 5 + 5) for i in range(5))
        links = edges | {(j, i) for i, j in edges}
        for row in rows:
            image = row["image"]
            self.assertCountEqual(image, range(10))
            self.assertEqual({(image[i], image[j]) for i, j in links}, links)
            for i, target in enumerate(image):
                self.assertEqual({row["p"][v] for v in pairs[i]}, pairs[target])
        self.assertEqual(len(d["rings"]), 8)
        for n, table in enumerate(d["rings"], 3):
            self.assertEqual(len(table), 2 * n)
            self.assertEqual(len(set(map(tuple, table))), 2 * n)
            for k, image in enumerate(table):
                self.assertCountEqual(image, range(n))
                for i in range(n):
                    self.assertEqual(image[i], (k + (i if k < n else -i)) % n)

    def test_circulant_steps_and_deleted_vertices(self):
        from math import gcd
        data = self.db["cirSteps"]
        self.assertEqual(data["ordered"], [[0, 1], [0, 2], [1, 2]])
        self.assertEqual(data["fork"], [[0, 1], [0, 2]])
        self.assertEqual(len(data["shifts"]), 11)
        for n, table in enumerate(data["shifts"], 2):
            self.assertEqual(table, [[(i + k) % n for i in range(n)] for k in range(n)])
            for mask in range(1 << (n - 1)):
                steps = [k for k in range(1, n) if mask >> (k - 1) & 1]
                reach = {0}
                queue = [0]
                for x in queue:
                    for k in steps:
                        y = table[k][x]
                        if y not in reach:
                            reach.add(y)
                            queue.append(y)
                self.assertEqual(reach, set(range(0, n, gcd(n, *steps))))
        self.assertEqual(data["cases"], [[8, 1, 2], [8, 1, 5], [8, 1, 4], [8, 1, 3],
                                         [3, 1], [4, 1, 2], [8, 1, 3, 4], [8, 2, 4]])
        for x, y in itertools.product(range(3), repeat=2):
            f = dict(zip((v for v in range(3) if v != x), (v for v in range(3) if v != y)))
            self.assertTrue(all(f[i] < f[j] for i, j in data["ordered"] if i != x and j != x))
            f[x] = y
            self.assertEqual(x == y, all(f[i] < f[j] for i, j in data["ordered"]))

    def test_semisymmetry_and_four_step_walks(self):
        data = self.db["semi"]
        self.assertEqual(data["prism"], [[(i % 3 == j % 3) != (i // 3 == j // 3)
                                         for j in range(6)] for i in range(6)])
        self.assertEqual(data["isolate"], [[i != j and max(i, j) < 3 for j in range(4)] for i in range(4)])
        pts = list(itertools.product(range(5), [False, True]))
        pairs = list(itertools.combinations(range(5), 2))
        self.assertEqual(data["points"], [list(p) for p in pts])
        self.assertEqual(data["pairs"], [list(p) for p in pairs])
        self.assertEqual(data["folk"], [[i in e for e in pairs] for i, _ in pts])
        grid = list(itertools.product(range(3), repeat=3))
        self.assertEqual(data["triples"], [list(t) for t in grid])
        self.assertEqual(data["gray"], [[v[(k + 1) % 3] == a and v[(k + 2) % 3] == b
                                        for k, a, b in grid] for v in grid])
        for key, degree in (("folk", 4), ("gray", 3)):
            t = data[key]
            m = len(t)
            edges = [{m + j for j, h in enumerate(row) if h} for row in t]
            edges += [{i for i, h in enumerate(col) if h} for col in zip(*t)]
            if key == "folk":
                self.assertEqual(len(set(map(frozenset, edges[:m]))), 5)
                self.assertEqual(len(set(map(frozenset, edges[m:]))), 10)
            for start, row in enumerate(edges):
                self.assertEqual(len(row), degree)
                layer = {start}
                for k in range(1, 7):
                    layer = {y for x in layer for y in edges[x]}
                    if key == "gray" and k == 4:
                        self.assertEqual(len(layer), 19 if start < m else 23)
                self.assertEqual(len(layer), m)

    def test_five_vertex_fragment_example(self):
        data = self.db["atom"]
        universe = set(range(5))
        arcs = {tuple(e) for e in data["arcs"]}
        self.assertEqual((len(arcs), len(data["sets"])), (11, 30))
        self.assertEqual({tuple(z["set"]) for z in data["sets"]},
                         {t for n in range(1, 5) for t in itertools.combinations(range(5), n)})
        cuts = set()
        for i in universe:
            active = universe - {i}
            for j in active:
                reached = {j}
                for _ in range(3):
                    reached |= {y for x, y in arcs if x in reached and y in active}
                if active != reached:
                    cuts.add(i)
        self.assertEqual(cuts, {1, 2})
        for key, edges, expected in [("out", arcs, {(0, 1), (3, 4)}),
                                     ("in", {(b, a) for a, b in arcs}, {(0, 2), (3, 4)})]:
            fragments, printed = set(), set()
            for row in data["sets"]:
                part = set(row["set"])
                border = {b for a, b in edges if a in part} - part
                self.assertEqual(row[key], sorted(border))
                if len(border) == 1 and border <= cuts:
                    printed.add(tuple(row["set"]))
                    if universe - part - border:
                        fragments.add(tuple(row["set"]))
            self.assertEqual(fragments, expected)
            self.assertEqual(printed - fragments, {(0, 2, 3, 4), (0, 1, 3, 4)})

    def test_four_pairs_and_two_separators(self):
        data = self.db["pairCut"]
        graph = set(map(tuple, data["edges"]))
        self.assertEqual(graph, {(x, y) for x in range(8) for y in range(x+1, 8)
                                 if (y-x) in {1, 3, 4, 5, 7}})
        universe = set(range(8))
        self.assertEqual([row["pair"] for row in data["atoms"]], [[i, i+4] for i in range(4)])
        separators = set()
        for n in range(1, 5):
            for xs in itertools.combinations(range(8), n):
                remain = universe - set(xs)
                component = {min(remain)}
                for _ in range(7):
                    component |= {z for e in graph if set(e) <= remain and component.intersection(e)
                                  for z in e}
                if component != remain:
                    separators.add(xs)
        self.assertEqual(separators, {(0, 2, 4, 6), (1, 3, 5, 7)})
        for row in data["atoms"]:
            pair, near = row["pair"], row["near"]
            self.assertIn(tuple(near), separators)
            self.assertTrue(set(near).isdisjoint(pair))
            for y in near:
                self.assertEqual(sum(y in e and bool(set(e).intersection(pair)) for e in graph), 2)
            for x in pair:
                self.assertEqual(sum(x in e and bool(set(e).intersection(near)) for e in graph), 4)

    def test_cayley_colors_and_abelian_labels(self):
        data = self.db["cay"]
        perms, mul, spin = (data[k] for k in ("perms", "mul", "spin"))
        self.assertEqual(set(map(tuple, perms)), set(itertools.permutations(range(3))))
        self.assertEqual(spin, [0, 4, 2, 3, 5, 1])
        self.assertNotIn(spin, mul)
        for i, a in enumerate(perms):
            for j, b in enumerate(perms):
                self.assertEqual(perms[mul[i][j]], [a[k] for k in b])
                for step in (1, 2):
                    self.assertEqual(mul[i][mul[j][step]], mul[mul[i][j]][step])
            self.assertEqual(spin[mul[i][2]], mul[spin[i]][2])
        labels = data["pairs"]
        self.assertEqual(set(map(tuple, labels)), set(itertools.product(range(4), range(2))))
        self.assertEqual(self.db["pairCut"]["edges"], [[i, j] for i, (a, b) in enumerate(labels)
            for j, (x, y) in enumerate(labels) if i < j and
            ((x-a) % 4, (y-b) % 2) in {(1, 0), (1, 1), (2, 0), (3, 0), (3, 1)}])

    def test_frucht_lengths_and_atoms(self):
        data = self.db["fr"]
        perms, nxt = data["perms"], data["next"]
        self.assertEqual(set(map(tuple, perms)), set(itertools.permutations(range(4))))
        self.assertEqual(perms[:4], [[0, 1, 2, 3], [1, 0, 2, 3], [2, 1, 3, 0], [2, 0, 3, 1]])
        self.assertEqual(data["lengths"], [[0, 1], [2, 3], [4, 5]])
        for i, row in enumerate(nxt):
            for j, dest in enumerate(row, 1):
                self.assertEqual(perms[dest], [perms[i][k] for k in perms[j]])
            pair = {i, row[0]}
            out = {v for u in pair for v in nxt[u]} - pair
            incoming = {u for u, r in enumerate(nxt) if pair.intersection(r)} - pair
            self.assertEqual(len(out), 2)
            self.assertEqual(len(incoming), 4)
        for count, hues, vertices, edges in [(6, 2, 66, 72), (24, 3, 528, 576)]:
            self.assertEqual(count * (1 + sum(sum(p)+2 for p in data["lengths"][:hues])), vertices)
            self.assertEqual(vertices + count*(hues-1), edges)
        ref = data["reflect"]
        self.assertEqual([ref[i] for i in (0, 4, 8)], [1, 9, 5])
        self.assertEqual([ref[i] for i in ref], list(range(12)))
        links = {(v, (v + (2 if v%4 == 2 else 1)) % 12) for v in range(12) if v%4 != 3}
        links |= {(i, i+1) for i in (2, 6, 10)}
        self.assertEqual({frozenset(e) for e in links}, {frozenset((ref[u], ref[v])) for u, v in links})

    def test_fixed_pairs_and_disconnected_line_graph(self):
        rows = self.db["petAct"]["acts"]
        from collections import Counter
        histogram = Counter()
        for row in rows:
            p, image = row["p"], row["image"]
            if p == list(range(5)) or any(p[j] != i for i, j in enumerate(p)):
                continue
            fixed = [i for i, v in enumerate(image) if i == v]
            swaps = [i for i, j in enumerate(p) if i < j]
            histogram[len(swaps), len(fixed)] += 1
            for i in swaps:
                self.assertIn({i, p[i]}, [set(self.db["petAct"]["pairs"][v]) for v in fixed])
        self.assertEqual(histogram, {(1, 4): 10, (2, 2): 15})
        table = self.db["invol"]
        self.assertCountEqual([tuple(sorted(e)) for e in table["edges"]], list(itertools.combinations(range(4), 2)))
        self.assertEqual(table["steps"], [[0, 1], [0, 2], [0, 4], [0, 5]])
        for x, y in itertools.product(range(12), repeat=2):
            a, i = divmod(x, 6)
            b, j = divmod(y, 6)
            meet = a == b and i != j and not set(table["edges"][i]).isdisjoint(table["edges"][j])
            self.assertEqual(meet, [(b - a) % 2, (j - i) % 6] in table["steps"])

    def test_six_vertex_cayley_tables(self):
        from collections import Counter
        tables = self.db["vt6"]
        self.assertEqual(len(tables), 2**10)
        same_degrees = 0
        histogram = Counter()
        for mask, (a, b, cyclic, symmetric) in enumerate(tables):
            bits = [(mask >> i) & 1 for i in range(10)]
            row = [[0] + bits[:2], bits[2:5], bits[5:8], [0] + bits[8:]]
            vertices = range(6)
            pairs = list(itertools.product(vertices, repeat=2))
            adj = {(x, y): row[2*(x//3) + y//3][(y-x) % 3] for x, y in pairs}
            for x in vertices:
                closed = sum(adj[x, y]*adj[y, z]*adj[z, x] for y, z in pairs)
                self.assertEqual([sum(adj[x, y] for y in vertices),
                                  sum(adj[y, x] for y in vertices), closed], a if x < 3 else b)
            for sign, choices in enumerate((cyclic, symmetric)):
                expected = []
                diff = {(x, y): ((x//3+y//3) % 2)*3 + ((x-y if sign and x >= 3 else y-x) % 3)
                        for x, y in pairs}
                for k in range(3):
                    skew = [0, 1, 2] + [3+(i+k) % 3 for i in range(3)]
                    if all(adj[skew[x], skew[y]] == adj[0, skew[diff[x, y]]] for x, y in pairs):
                        expected.append(k)
                self.assertEqual(expected, choices)
            self.assertEqual(a == b, bool(cyclic or symmetric))
            same_degrees += a[:2] == b[:2]
            histogram[bool(cyclic), bool(symmetric)] += 1
        self.assertEqual(same_degrees, 120)
        self.assertEqual(histogram, {(False, False): 928, (True, False): 64,
                                     (False, True): 16, (True, True): 16})

    def test_cartesian_tours_and_cube_edges(self):
        demo = self.db["boxDemo"]
        self.assertEqual([len(demo[k]) for k in ("grids", "belts", "tori")], [6, 4, 64])
        for n, grids in enumerate(demo["grids"], 3):
            self.assertEqual(len(grids), 6)
            prev = set()
            for m, raw in enumerate(grids, 1):
                p = [(i if m%2 else -i%n, j) for i, j in raw]
                self.assertEqual(len(p), n*m)
                self.assertEqual(set(p), set(itertools.product(range(n), range(m))))
                edges = {frozenset(e) for e in zip(p, p[1:]+p[:1])}
                ring = {frozenset(((i, m-1), ((i+1)%n, m-1))) for i in range(n)}
                if m == 1:
                    self.assertEqual(edges, ring)
                else:
                    self.assertEqual(len((prev | ring)-edges), 2)
                    added = edges-(prev | ring)
                    self.assertEqual(len(added), 2)
                    for (x, y), (u, v) in added:
                        self.assertTrue(x == u and {y, v} == {m-1, m-2})
                prev = edges
        for n, rows in enumerate(demo["belts"], 2):
            self.assertEqual(len(rows), 2**(n-1)-1)
            for k, row in enumerate(rows, 2):
                for x, i in itertools.product(range(2**n), range(n)):
                    mask = (1 << (n-1)) | (1 << i)
                    p = [a ^ x ^ (mask if ((a >> i) ^ (a >> (n-1))) & 1 else 0) for a in row]
                    self.assertEqual((p[0], p[-1]), (x, x ^ (1 << i)))
                    self.assertEqual(len(p), 2*k)
                    self.assertEqual(len(set(p)), 2*k)
                    self.assertTrue(all(0 <= v < 2**n for v in p))
                    self.assertTrue(all((a^b).bit_count() == 1 for a, b in zip(p, p[1:]+p[:1])))
        for mask, steps in enumerate(demo["tori"]):
            self.assertEqual(steps, [((i+3)%6 if (mask >> i) & 1 else i//3*3+(i+1)%3)
                                     for i in range(6)])
            self.assertEqual(len(set(steps)) == 6, mask in (0, 63))
            i = 0
            visited = set()
            while i not in visited:
                visited.add(i)
                i = steps[i]
            self.assertFalse(i == 0 and len(visited) == 6)

    def test_cartesian_layer_counts(self):
        demo = self.db["boxCut"]
        table = demo["sets"]
        self.assertEqual(len(table), 254)
        vertices, edges, cuts = [], [], set()
        for k, (inside, border, rest, cross) in enumerate(table, 1):
            self.assertEqual(inside, [i for i in range(8) if k & (1 << i)])
            expected = {(i, j) for i in inside for j in range(8) if j not in inside and
                        (i % 4 == j % 4 or (i // 4 == j // 4 and (i-j) % 4 in (1, 3)))}
            self.assertCountEqual(map(tuple, cross), expected)
            self.assertCountEqual(border, {j for i, j in expected})
            self.assertEqual(rest, sorted(set(range(8))-set(inside)-set(border)))
            if rest:
                self.assertGreaterEqual(len(border), 3)
                if len(border) == 3:
                    vertices.append(k)
                    cuts.add(tuple(sorted(border)))
            self.assertGreaterEqual(len(cross), 3)
            if len(cross) == 3:
                edges.append(k)
            if k == 228:
                self.assertEqual((inside, sorted(border), rest), ([2, 5, 6, 7], [1, 3, 4], [0]))
                self.assertEqual([sum(i//4 == y for i in border) for y in [0, 1]], [2, 1])
        self.assertEqual((len(vertices), len(edges), len(cuts)), (16, 16, 8))
        self.assertEqual((demo["vertex"], demo["edge"]), (vertices, edges))

    def test_prism_cayley_multiplication_and_tours(self):
        self.assertEqual(len(self.db["boxRing"]), 8)
        for n, record in enumerate(self.db["boxRing"], 3):
            options = record["moves"]
            self.assertEqual(len(options), 2*n)
            for i, row in enumerate(options):
                b, j = divmod(i, n)
                self.assertEqual(row, [i, (1-b)*n+j, b*n+(j+1)%n, b*n+(j-1)%n])
            for mode in ("directed", "undirected"):
                p = record[mode]
                self.assertCountEqual(p, range(2*n))
                self.assertEqual(p[0], 0)
                for i, j in zip(p, p[1:]):
                    self.assertIn(j, options[i][1:(3 if mode == "directed" else 4)])
                if mode == "directed":
                    self.assertEqual(p, [(i%2)*n+i//2 if i%4<2 else (1-i%2)*n+i//2 for i in range(2*n)])
                    self.assertEqual(options[p[-1]][2], (n%2)*n)
                    self.assertEqual(0 in options[p[-1]][1:3], n%2 == 0)
                else:
                    self.assertIn(0, options[p[-1]][1:])

    def test_transposition_graphs_and_common_neighbors(self):
        data = self.db["swapShow"]
        pairs = list(itertools.combinations(range(4), 2))
        self.assertEqual(data["pairs"], [list(p) for p in pairs])
        rows = {tuple(r[0]): [tuple(w) for w in r[1:]] for r in data["rows"]}
        self.assertEqual(len(data["rows"]), 24)
        self.assertCountEqual(rows, itertools.permutations(range(1, 5)))
        for p, row in rows.items():
            self.assertEqual(len(row), 6)
            for (x, y), q in zip(pairs, row):
                want = list(p)
                want[x], want[y] = p[y], p[x]
                self.assertEqual(q, tuple(want))
        self.assertEqual(len(data["sets"]), 64)
        unit = (1, 2, 3, 4)
        for mask, edges in enumerate(data["sets"]):
            self.assertEqual(edges, [j for j in range(6) if mask & (1 << j)])
            neighbors = {i: {rows[rows[unit][i]][j] for j in edges} for i in edges}
            for i, j in itertools.combinations(edges, 2):
                extra = (neighbors[i] & neighbors[j]) - {unit}
                self.assertEqual(len(extra) == 1, set(pairs[i]).isdisjoint(pairs[j]))
                self.assertLessEqual(len(extra), 2)
            for triple in itertools.combinations(edges, 3):
                equal = set.intersection(*(neighbors[i] for i in triple)) == {unit}
                meet = all(set(pairs[i]) & set(pairs[j]) for i, j in itertools.combinations(triple, 2))
                self.assertEqual(equal and meet, bool(set.intersection(*(set(pairs[i]) for i in triple))))

    def test_alternating_networks_and_steps(self):
        data = self.db["altNet"]
        for n, labels, table in [(3, data["small"], data["triangle"]), (4, data["large"], data["steps"])]:
            even = [list(p) for p in itertools.permutations(range(1, n+1))
                    if sum(a > b for a, b in itertools.combinations(p, 2)) % 2 == 0]
            self.assertCountEqual(labels, even)
            self.assertEqual(labels[0], list(range(1, n+1)))
            self.assertEqual(len(table), len(labels))
            gens = [[2,3,1], [3,1,2]] if n == 3 else [
                [2,3,1,4], [3,1,2,4], [2,1,4,3], [2,4,3,1], [4,1,3,2]]
            for i, p in enumerate(labels):
                self.assertEqual([labels[k] for k in table[i]], [[p[j-1] for j in g] for g in gens])
            for cols in ([[0,1]] if n == 3 else [[0,1,2], [0,1,3,4]]):
                links = {(i, row[j]) for i, row in enumerate(table) for j in cols}
                self.assertEqual(links, {(b,a) for a,b in links})
                self.assertEqual(len(links), len(labels)*len(cols))
                seen = {0}
                for _ in labels:
                    seen |= {b for a,b in links if a in seen}
                self.assertEqual(len(seen), len(labels))

    def test_five_transposition_networks(self):
        d, full = self.db["swapFamily"], self.db["swapShow"]
        for n, key in [(2, "two"), (3, "three")]:
            labels = [row[0] for row in d[key]]
            self.assertCountEqual(labels, map(list, itertools.permutations(range(1, n+1))))
            for row in d[key]:
                self.assertEqual(len(row), n*(n-1)//2+1)
                for (i,j), dest in zip(itertools.combinations(range(n), 2), row[1:]):
                    p = list(row[0])
                    p[i], p[j] = p[j], p[i]
                    self.assertEqual(p, dest)
        for name, second in (("star",2), ("bubble",3)):
            order = d[name]
            self.assertCountEqual(order, range(6))
            for i,v in enumerate(order):
                self.assertEqual(d["three"][v][1 if i%2 == 0 else second], d["three"][order[(i+1)%6]][0])
        self.assertEqual(d["masks"], [7,41,30,45,63,52])
        rings = []
        for mask,size in zip(d["masks"], [36,36,48,48,72,36]):
            links = {(tuple(r[0]),tuple(r[j+1])) for r in full["rows"] for j in full["sets"][mask]}
            self.assertEqual(len(links), 2*size)
            self.assertEqual(links, {(b,a) for a,b in links})
            seen = {(1,2,3,4)}
            for _ in range(24):
                seen |= {b for a,b in links if a in seen}
            self.assertEqual(len(seen), 24)
            rings.append(links)
        def conj(p):
            return tuple((1,3,2,4)[p[i]-1] for i in (0,2,1,3))
        self.assertEqual({(conj(a),conj(b)) for a,b in rings[2]}, rings[3])

    def test_replacement_product_ports_and_automorphisms(self):
        d, an = self.db["portNet"], self.db["altNet"]
        self.assertEqual(d["local"], [[j for j in range(6) if i%3 != j%3] for i in range(6)])
        self.assertEqual(d["dest"], [[1,3,2],[0,2,3],[0,1,3],[2,1,0]])
        self.assertCountEqual(sum(d["labels"], []), range(12))
        links = set()
        for x in range(4):
            for i in range(3):
                code = d["labels"][x][i]
                y,j = d["other"][x][i]
                self.assertEqual(y, d["dest"][x][i])
                self.assertEqual(d["other"][y][j], [x,i])
                self.assertEqual(d["labels"][y][j], an["steps"][code][2])
                self.assertEqual(set(an["steps"][code][:2]), set(d["labels"][x])-{code})
                for k in an["steps"][code][:3]:
                    links.add(tuple(sorted([code,k])))
        self.assertEqual(len(links),18)

    def test_truncated_tetrahedron_minimum_edge_cuts(self):
        data, port = self.db["portCut"], self.db["portNet"]
        edges = sorted(tuple(e) for e in data["edges"])
        self.assertEqual(edges, [(a,b) for a,b in itertools.combinations(range(12),2)
            if a//3==b//3 or port["other"][a//3][a%3] == list(divmod(b,3))])
        cuts = {k:tuple((a,b) for a,b in edges if (k>>a ^ k>>b)&1) for k in range(1,2048)}
        self.assertEqual(len(set(cuts.values())),2047)
        self.assertEqual(min(map(len,cuts.values())),3)
        self.assertEqual(data["minima"], [k for k,v in cuts.items() if len(v)==3])
        self.assertEqual(len(data["minima"]),16)
        self.assertEqual(data["single"], [1<<i for i in range(11)]+[2047])
        self.assertEqual(data["tri"], [7,56,448,511])
        self.assertCountEqual(data["minima"], data["single"]+data["tri"])
        for k in data["minima"]:
            self.assertEqual(sum(a//3 == b//3 for a,b in cuts[k]), 2 if k in data["single"] else 0)

    def test_cyclic_actions_and_semidirect_inverse(self):
        self.assertEqual(len(self.db["rotateBits"]),8)
        for n,(old,new) in enumerate(self.db["rotateBits"],1):
            self.assertEqual(old, [[(k-i-1)%n for k in range(n)] for i in range(n)])
            self.assertEqual(new, [[(k+i)%n for k in range(n)] for i in range(n)])
            for table in (old,new):
                self.assertEqual(sorted(row[0] for row in table),list(range(n)))
            for i,j,k in itertools.product(range(n),repeat=3):
                self.assertEqual(old[i][old[j][k]],old[(i+j+1)%n][k])
                self.assertEqual(old[i][old[j][k]]==old[(i+j)%n][k],n==1)
                self.assertEqual(new[i][new[j][k]],new[(i+j)%n][k])
            def act(i,x):
                return sum(((x>>k)&1)<<t for k,t in enumerate(new[i%n]))
            for x,i in itertools.product(range(2**n),range(n)):
                y = act(-i,x)
                self.assertEqual(x ^ act(i,y),0)
                self.assertEqual(y ^ act(-i,x),0)

    def test_port_switch_obstructs_transitivity(self):
        self.assertEqual(len(self.db["portSwap"]),2)
        for mode,rows in enumerate(self.db["portSwap"]):
            self.assertEqual(len(rows),16)
            adj = {}
            def swap(x,i):
                return 1-i if mode and x==0 and i<2 else i
            for x,row in enumerate(rows):
                self.assertEqual(len(row),4)
                for i,(y,j) in enumerate(row):
                    k=swap(x,i)
                    self.assertEqual((y,j),(x^(1<<k),swap(y,k)))
                    self.assertEqual(rows[y][j],[x,i])
                    adj[x,i] = {(y,j),(x,(i+1)%4),(x,(i-1)%4)}
            self.assertEqual(sum(map(len,adj.values())),192)
            def counts(src):
                reach,layer = {src}, {src}
                sizes = [1]
                while layer:
                    layer = {v for u in layer for v in adj[u]} - reach
                    reach.update(layer)
                    if layer:
                        sizes.append(len(reach))
                self.assertEqual(len(reach),64)
                return sizes
            results = {v:counts(v) for v in adj}
            if mode:
                self.assertEqual(results[0,0][4],29)
                self.assertEqual(results[1,1][4],28)
            else:
                self.assertTrue(all(row == [1,4,9,17,28,41,54,62,64] for row in results.values()))

    def test_cube_replacement_degrees_and_labels(self):
        for kind, d in (("ccc", 3), ("hhc", 4), ("full", 4)):
            rows = self.db["cubeNet"][kind]
            self.assertEqual(len(rows), 2**d)
            edges = set()
            for u, row in enumerate(rows):
                self.assertEqual(len(row), d)
                for i, links in enumerate(row):
                    if kind == "ccc":
                        local = [(i+1) % 3, (i-1) % 3]
                    elif kind == "hhc":
                        local = [i ^ 1, i ^ 2]
                    else:
                        local = [(i+j) % 4 for j in (1, 2, 3)]
                    bit = 2-i if d == 3 else i
                    self.assertEqual(links, [[u, j] for j in local] + [[u ^ (1 << bit), i]])
                    for v, j in links:
                        self.assertIn([u, i], rows[v][j])
                        edges.add(tuple(sorted(((u, i), (v, j)))))
            self.assertEqual(len(edges), {"ccc": 36, "hhc": 96, "full": 128}[kind])

    def test_clique_affine_actions(self):
        data = self.db["cliqueNet"]
        tables = dict(data["actions"])
        prime_powers = {2, 3, 4, 5, 7, 8, 9, 11}
        self.assertEqual(set(tables), prime_powers)
        self.assertEqual(data["orders"], [[q, q in prime_powers] for q in range(2, 13)])
        for q, table in tables.items():
            def add(i, j):
                if q == 9:
                    return (i % 3+j % 3) % 3 + 3*((i//3+j//3) % 3)
                return i ^ j if q in (4, 8) else (i+j) % q

            def mul(i, j):
                if q == 9:
                    a, b, c, d = i % 3, i//3, j % 3, j//3
                    return (a*c-b*d) % 3 + 3*((a*d+b*c) % 3)
                if q not in (4, 8):
                    return i*j % q
                v = 0
                while j:
                    if j & 1:
                        v ^= i
                    i *= 2
                    if i >= q:
                        i ^= {4: 7, 8: 11}[q]
                    j //= 2
                return v

            points = range(q)
            pairs = {(i, j) for i in points for j in points if i != j}
            perms = []
            self.assertEqual(len(table), q)
            for i in points:
                self.assertEqual(len(table[i]), q)
                self.assertEqual(table[i][i], [])
            for i, j in pairs:
                p = table[i][j]
                factor = next(k for k in points if add(i, k) == j)
                self.assertEqual(p, [add(i, mul(factor, z)) for z in points])
                self.assertEqual(sorted(p), list(points))
                perms.append(tuple(p))
            for i, j in pairs:
                self.assertEqual({(p[i], p[j]) for p in perms}, pairs)
            group = set(perms)
            for f in perms:
                for g in perms:
                    self.assertIn(tuple(f[i] for i in g), group)

    def test_lexicographic_spanning_copy(self):
        t = self.db["lexNet"]
        self.assertEqual(len(t), 12)
        across = self.db["portNet"]["other"]
        for i in range(12):
            self.assertEqual(len(t[i]), 12)
            for j in range(12):
                a, b = divmod(i, 3)
                if i == j:
                    expected = 0
                elif i//3 == j//3:
                    expected = 1
                elif tuple(across[a][b]) == divmod(j, 3):
                    expected = 2
                else:
                    expected = 3
                self.assertEqual(t[i][j], expected)
                self.assertEqual(t[i][j], t[j][i])
            self.assertEqual([t[i].count(k) for k in range(4)], [1, 2, 1, 8])

    def test_distance_regular_graphs(self):
        for g, d in enumerate(self.db["distNet"]):
            self.assertEqual(len(d), 16)
            for x in range(16):
                self.assertEqual(len(d[x]), 16)
                for y in range(16):
                    i, j = divmod(x, 4)
                    a, b = divmod(y, 4)
                    if g:
                        expected = (i != a) + (j != b)
                    else:
                        steps = {(0, 1), (1, 0), (1, 1), (0, 3), (3, 0), (3, 3)}
                        expected = 0 if x == y else 1 if ((i-a) % 4, (j-b) % 4) in steps else 2
                    self.assertEqual(d[x][y], expected)
                    row = [d[x][z] for z in range(16) if d[y][z] == 1]
                    self.assertEqual([row.count(t) for t in range(3)],
                                     [[0, 6, 0], [1, 2, 3], [0, 2, 4]][expected])
            for y in (10, 6):
                a, b = [t for t in range(16) if d[0][t] == d[t][y] == 1]
                self.assertEqual(d[a][b], 1 if not g and y == 6 else 2)

    def test_polya_on_four_vertices(self):
        from itertools import combinations, permutations
        data = self.db["polya"]
        pairs = list(combinations(range(4), 2))
        self.assertEqual(data["ends"], [list(e) for e in pairs])
        self.assertEqual(len(data["rows"]), 24)
        self.assertEqual({tuple(r["permutation"]) for r in data["rows"]}, set(permutations(range(4))))
        images = [[] for _ in range(64)]
        total = 0
        for row in data["rows"]:
            p = row["permutation"]
            move = [pairs.index(tuple(sorted((p[a], p[b])))) for a, b in pairs]
            self.assertEqual(row["action"], move)
            for e in range(6):
                orbit = [e]
                while move[orbit[-1]] not in orbit:
                    orbit.append(move[orbit[-1]])
                self.assertEqual(row["roots"][e], min(orbit))
            fixed = 0
            for x in range(64):
                y = sum(1 << move[e] for e in range(6) if x & (1 << e))
                images[x].append(y)
                fixed += x == y
            self.assertEqual(fixed, row["fixed"])
            total += fixed
        self.assertEqual(total, 264)
        reps = {min(orbit) for orbit in images}
        self.assertEqual(len(reps), 11)
        self.assertEqual([sum(x.bit_count() == i for x in reps) for i in range(7)],
                         [1, 1, 2, 3, 2, 1, 1])

    def test_higman_sims(self):
        from itertools import combinations
        from math import lcm
        data = self.db["hsNet"]
        rows = [set(r) for r in data["adj"]]
        self.assertEqual(len(rows), 100)
        self.assertEqual(rows[0], set(range(1, 23)))
        for x, row in enumerate(rows):
            self.assertNotIn(x, row)
            self.assertEqual(len(row), 22)
            self.assertEqual(sorted(row), data["adj"][x])
            for y in range(x):
                self.assertEqual(x in rows[y], y in row)
                self.assertEqual(len(row & rows[y]), 0 if x in rows[y] else 6)
        poly = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
        words = [0]
        for shift in range(12):
            words += [w ^ (poly << shift) for w in words]
        blocks = sorted(tuple(i + 1 for i in range(22) if w >> i & 1) for w in words
                        if w >> 22 and w.bit_count() == 7)
        self.assertEqual(len(blocks), 77)
        self.assertEqual([tuple(sorted(r & rows[0])) for r in rows[23:]], blocks)
        self.assertEqual(sorted(t for b in blocks for t in combinations(b, 3)),
                         list(combinations(range(1, 23), 3)))
        for j, b in enumerate(blocks, 23):
            self.assertEqual(rows[j], set(b) | {k for k, c in enumerate(blocks, 23)
                                               if set(b).isdisjoint(c)})
        perms = [a["images"] for a in data["actions"]]
        self.assertEqual(len(perms), 10)
        for i, perm in enumerate(perms):
            self.assertEqual(sorted(perm), list(range(100)))
            unseen, cycles, order = set(range(100)), 0, 1
            for x in range(100):
                self.assertEqual({perm[v] for v in rows[x]}, rows[perm[x]])
                if x in unseen:
                    y, size = x, 0
                    while y in unseen:
                        unseen.remove(y)
                        y, size = perm[y], size + 1
                    self.assertEqual(y, x)
                    order = lcm(order, size)
                    cycles += 1
            self.assertEqual(order, data["actions"][i]["order"])
            self.assertEqual(cycles % 2, int(i == 9))
        fixed, size = [], 1
        for v, n in zip((0, 1, 2, 3, 4, 9), (100, 22, 21, 20, 16, 3)):
            orbit = [v]
            for y in orbit:
                for p in perms[:8]:
                    if all(p[j] == j for j in fixed) and p[y] not in orbit:
                        orbit.append(p[y])
            self.assertEqual(len(orbit), n)
            fixed.append(v)
            size *= n
        self.assertEqual(size, 44352000)
        fixed, cap = [], 1
        for v, n in zip((0, 1, 2, 3, 23, 4, 9, 12), (100, 22, 21, 20, 1, 16, 3, 2)):
            choices = [x for x in range(100) if x not in fixed and
                       rows[x].intersection(fixed) == rows[v].intersection(fixed)]
            self.assertEqual(len(choices), n)
            fixed.append(v)
            cap *= n
        for _ in range(3):
            tags = [row.intersection(fixed) for row in rows]
            fixed += [v for v, tag in enumerate(tags) if tags.count(tag) == 1 and v not in fixed]
        self.assertEqual(len(fixed), 100)
        self.assertEqual(cap, 2 * size)

    def test_maximum_degree_and_diameter(self):
        graphs = self.db["dsNet"]
        self.assertEqual(set(graphs), {"a", "b", "five", "seven"})
        data = {r["id"]: r for r in self.db["targets"]}
        self.assertEqual(data["text-1.9-max"]["state"], "proved")
        self.assertEqual(data["text-1.9-missing57"]["state"], "stated")
        for k, order, degree, diameter in (("a", 20, 3, 3), ("b", 15, 4, 2),
                                           ("five", 24, 5, 2), ("seven", 50, 7, 2)):
            adj = graphs[k]
            self.assertEqual(len(adj), order)
            longest = 0
            for x, neighbors in enumerate(adj):
                self.assertEqual(len(neighbors), degree)
                self.assertEqual(sorted(set(neighbors)), neighbors)
                self.assertNotIn(x, neighbors)
                for y in neighbors:
                    self.assertIn(x, adj[y])
                seen, layer, steps = {x}, {x}, 0
                while len(seen) < order:
                    layer = {z for y in layer for z in adj[y]} - seen
                    self.assertTrue(layer)
                    seen.update(layer)
                    steps += 1
                longest = max(longest, steps)
            self.assertEqual(longest, diameter)
        for i, a in itertools.product(range(5), repeat=2):
            x = 5 * i + a
            neighbors = {5 * i + (a + s) % 5 for s in (-1, 1)}
            neighbors.update(25 + j * 5 + (a + i * j) % 5 for j in range(5))
            self.assertEqual(set(graphs["seven"][x]), neighbors)
            neighbors = {25 + 5 * i + (a + s) % 5 for s in (-2, 2)}
            neighbors.update(j * 5 + (a - i * j) % 5 for j in range(5))
            self.assertEqual(set(graphs["seven"][25 + x]), neighbors)
        self.assertEqual(graphs["a"][5], [0, 11, 18])
        self.assertEqual(graphs["b"][0], [1, 4, 8, 10])

    def test_moore_uniqueness(self):
        statements = {r["id"]: r for r in self.db["targets"]}
        for d, order, num in ((2, 5, 1), (3, 10, 12), (7, 50, 1260)):
            row = statements[f"text-1.9-unique{d}"]
            self.assertEqual(row["state"], "proved")
            self.assertIn(f"Xu.MooreUnique.unique{d}", row["declarations"].split())
            adj = [set() for _ in range(order)]
            if d == 7:
                adj = list(map(set, self.db["dsNet"]["seven"]))
            else:
                for x, y in self.db["colors"][d - 2]["edges"]:
                    adj[x].add(y)
                    adj[y].add(x)
            rings = set()
            for x in range(order):
                for y in adj[x]:
                    for z in adj[y] - {x}:
                        for w in adj[z] - {y}:
                            last, = adj[x] & adj[w]
                            rings.add(frozenset((x, y, z, w, last)))
            self.assertEqual(len(rings), num)
            self.assertEqual(10 * num, order * d * (d - 1) ** 2)
            for ring in rings:
                self.assertEqual(len(ring), 5)
                if d == 2:
                    continue
                side = set.union(*(adj[x] for x in ring)) - ring
                self.assertEqual(len(side), order // 2)
                pieces = []
                seen = set()
                for v in range(order):
                    if v in seen:
                        continue
                    group = [v]
                    seen.add(v)
                    for x in group:
                        nbrs = {y for y in adj[x] if (y in side) == (x in side)}
                        if len(nbrs) != 2:
                            self.fail((x, ring))
                        group.extend(nbrs - seen)
                        seen.update(nbrs)
                    self.assertEqual(len(group), 5)
                    pieces.append(set(group))
                for group in pieces:
                    for x in range(order):
                        if (x in side) != (group <= side) and len(group & adj[x]) != 1:
                            self.fail((ring, group, x))
        self.assertIn("Xu.MooreUnique.counts", statements["text-1.9-cyclecount"]["declarations"].split())

    def test_triFlow_three(self):
        by_id = {r["id"]: r for r in self.db["targets"]}
        self.assertEqual(by_id["conj-6.4.3"]["state"], "stated")
        for key in ("sixedge", "eightedge", "boundary", "nofive", "fluxthree"):
            self.assertEqual(by_id["text-6.4-" + key]["state"], "proved")
        for data, sizes, count in zip(self.db["triFlow"], [[3, 3, 4], [2, 2, 5]], [8, 6], strict=True):
            self.assertEqual(data["sizes"], sizes)
            edges = [(i, (i + 1) % 3) for i, n in enumerate(sizes) for _ in range(n)]
            cuts = [sum((a == v) != (b == v) for a, b in edges) for v in range(3)]
            self.assertEqual(cuts, [7, data["lambda"], 7])
            self.assertEqual(data["lambda"], min(cuts))
            rows = data["rows"]
            self.assertEqual([tuple(r["pos"]) for r in rows], list(itertools.product(*(range(n + 1) for n in sizes))))
            self.assertEqual({tuple(r["beta"]) for r in rows}, {(i, j, (-i-j) % 3) for i in range(3) for j in range(3)})
            self.assertEqual(sum(bool(r["lift"]) for r in rows), count)
            def net(values):
                delta = [0] * 3
                for (a, b), w in zip(edges, values, strict=True):
                    delta[a] += w
                    delta[b] -= w
                return delta
            for r in rows:
                units = [w for m, n in zip(r["pos"], sizes) for w in [1]*m + [-1]*(n-m)]
                self.assertEqual(r["start"], units)
                self.assertEqual(r["excess"], net(units))
                self.assertEqual(r["beta"], [v % 3 for v in net(units)])
                self.assertEqual(bool(r["lift"]), not any(r["beta"]))
                if r["lift"]:
                    self.assertEqual(net(r["lift"]), [0]*3)
                    for a, b in zip(units, r["lift"]):
                        self.assertIn(abs(b), (1, 2))
                        self.assertEqual(a % 3, b % 3)

    def test_kwFlow_extensions(self):
        by_id = {r["id"]: r for r in self.db["targets"]}
        self.assertEqual(by_id["conj-6.4.3"]["state"], "stated")
        for suffix in ("kochol", "kwidth", "kodd", "kextend", "kbits", "kpair", "kroot", "ktable"):
            self.assertEqual(by_id["text-6.4-" + suffix]["state"], "proved")
        vertices = range(5)
        choices = list(itertools.product((1, 2), repeat=2))
        def legal(p):
            return all((sum(p[i]) - sum(p[i - 1])) % 3 for i in vertices)
        valid = {p for p in itertools.product(choices, repeat=5) if legal(p)}
        rows = self.db["kwFlow"]
        self.assertEqual(len(rows), 100)
        self.assertEqual({tuple(map(tuple, r["pair"])) for r in rows}, valid)
        self.assertEqual(len({tuple(r["sum"]) for r in rows}), 30)
        for r in rows:
            pairs = r["pair"]
            sums = [sum(p) % 3 for p in pairs]
            self.assertEqual(sums, r["sum"])
            self.assertEqual(r["spoke"], [(sums[i - 1] - sums[i]) % 3 for i in vertices])
            self.assertEqual(sum(r["spoke"]) % 3, 0)
            self.assertEqual(r["ok"], [bool(sums[i - 1] and sums[i]) for i in vertices])
            self.assertTrue(any(r["ok"]))
            for i in vertices:
                if r["ok"][i]:
                    m = r["spoke"][i]
                    self.assertEqual(pairs[i], [3 - m, 3 - m])
                    self.assertEqual(pairs[i - 1], [m, m])
        edges = [(i, 5) for i in vertices] + 2 * [(i, (i + 1) % 5) for i in vertices]
        sizes = [sum((mask >> u ^ mask >> v) & 1 for u, v in edges) for mask in range(1, 32)]
        self.assertEqual(min(sizes), 5)

    def test_nine_by_nine(self):
        rows = self.db["nineGrid"]
        self.assertEqual([tuple(r["pair"]) for r in rows], list(itertools.product(range(3), repeat=2)))
        for a, row in enumerate(rows):
            r, s = row["pair"]
            self.assertEqual(row["values"].count(0), 3)
            for b, col in enumerate(rows):
                i, j = col["pair"]
                self.assertEqual(row["values"][b], (s + r * i + j) % 3)
                self.assertEqual(row["values"][b], col["values"][a])
        by_id = {r["id"]: r for r in self.db["targets"]}
        for suffix in ("component", "board", "fixed", "prime", "two", "large", "nine", "matrix", "eight"):
            self.assertEqual(by_id["text-7.2-least" + suffix]["state"], "proved")

    def test_quat_net(self):
        rows = self.db["quatNet"]
        self.assertEqual(len(rows), 8)
        self.assertEqual([r["image"] for r in rows], [0, 5, 6, 3, 4, 1, 2, 7])
        for g, r in enumerate(rows):
            self.assertEqual(r["near"], [g, (1, 4, 7, 2, 5, 0, 3, 6)[g],
                                            (2, 3, 4, 5, 6, 7, 0, 1)[g]])
            self.assertEqual(rows[r["image"]]["image"], g)
            self.assertEqual(sum(g in x["near"] for x in rows), 3)
            for h, s in enumerate(rows):
                self.assertEqual(h in r["near"], r["image"] in rows[s["image"]]["near"])
        by_id = {r["id"]: r for r in self.db["targets"]}
        for suffix in ("group", "core", "neighbor", "orbit", "rotation", "central", "invert",
                       "power", "quaternion"):
            self.assertEqual(by_id["text-7.2-least" + suffix]["state"], "proved")

    def test_orbit_matrices(self):
        tables = self.db["orbitBox"]
        self.assertEqual(len(tables), 14)
        codes = set()
        sizes = {}
        for table in tables:
            size, u, a = (table[t] for t in ("size", "order", "matrix"))
            sizes[size] = sizes.get(size, 0) + 1
            self.assertEqual(u, 5 if size == 40 else 9)
            m, n = len(a), len(a[0])
            self.assertTrue(all(len(r) == n for r in a))
            self.assertTrue(all(0 <= v <= 2 for r in a for v in r))
            self.assertTrue(all(1 <= sum(r) <= 3 for r in a + list(zip(*a))))
            b = sum(map(sum, a))
            self.assertEqual(u * (3 * (m + n) - b), 3 * size // 2)
            self.assertEqual(m * u + (3*n - b) * u // 3, size // 2)
            self.assertEqual(n * u + (3*m - b) * u // 3, size // 2)
            seen = {0}
            for _ in range(m+n):
                for i in range(m):
                    for j in range(n):
                        if a[i][j] and (i in seen or m+j in seen):
                            seen.update((i, m+j))
            self.assertEqual(len(seen), m + n)
            variants = [tuple(tuple(r[j] for j in perm) for r in rows)
                        for matrix in (a, list(zip(*a)))
                        for perm in itertools.permutations(range(len(matrix[0])))
                        for rows in itertools.permutations(matrix)]
            self.assertNotIn(min(variants), codes)
            codes.add(min(variants))
        self.assertEqual(sizes, {24: 1, 30: 1, 40: 6, 42: 3, 48: 3})
        by_id = {r["id"]: r for r in self.db["targets"]}
        for suffix in ("loose", "trunk", "links", "tips", "total", "join", "nineforms", "sort",
                       "corner", "fiveforms", "frames"):
            self.assertEqual(by_id["text-7.2-least" + suffix]["state"], "proved")

    def test_six_changes_of_edge(self):
        sample = self.db["edgeWalk"]
        edges = sample["edges"]
        self.assertEqual(len(edges), 36)
        self.assertEqual(len({tuple(e[:2]) for e in edges}), 36)
        self.assertEqual(sample["returns"], [2, 4, 4, 2])
        for start, e in enumerate(edges):
            i, g = divmod(start, 9)
            self.assertEqual(e[:2], [9 + g % 3 if i == 2 else g,
                                      9 + g % 3 if i == 1 else (g + (i == 0)) % 9])
            for side in range(2):
                others = {k for k, r in enumerate(edges) if k != start and e[side] == r[side]}
                self.assertEqual(set(e[2+2*side:4+2*side]), others)
                choices = [start]
                for j in range(6):
                    s = (side+j) % 2
                    choices = [v for k in choices for v in edges[k][2+2*s:4+2*s]]
                self.assertEqual(len(choices), 64)
                self.assertEqual(choices.count(start), sample["returns"][i])
        by_id = {r["id"]: r for r in self.db["targets"]}
        for suffix in ("flag", "tally", "exchange", "pick", "name", "step", "gain", "cover",
                       "tree", "code", "ninewires", "fivewires", "reduce", "walk"):
            self.assertEqual(by_id["text-7.2-least" + suffix]["state"], "proved")

    def test_cubic_minimum_certificates(self):
        batches = self.db["orbitAudit"]
        self.assertEqual(len(batches), 22)
        groups = {5: [0, 0, 0], 9: [0, 0, 0], 33: [0, 0, 0]}
        self.assertEqual({(q["matrix"], q["group"]) for q in batches},
                         {(i, k) for i in range(14) for k in ([9, 33] if i < 8 else [5])})
        for batch in batches:
            k = batch["group"]
            u = 9 if k == 33 else k
            slots = batch["slots"]
            table = self.db["orbitBox"][batch["matrix"]]
            self.assertEqual(table["order"], u)
            self.assertEqual(len(slots) * u * 2, table["size"] * 3)
            for i, row in enumerate(table["matrix"], 1):
                self.assertEqual(row, [slots.count([i, j+1]) for j in range(len(row))])
            self.assertEqual(len(batch["options"]), len(slots))
            for options in batch["options"]:
                self.assertTrue(options and len(options) == len(set(options)))
                self.assertTrue(set(options) <= set(range(u)))

            def add(a, b):
                if k == 33:
                    return (a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)
                return (a + b) % u

            certs = dict(zip(map(tuple, batch["other"]), batch["cases"]))
            self.assertEqual(len(certs), len(batch["other"]))
            self.assertEqual(len(certs), len(batch["cases"]))
            edges = list(itertools.product(range(len(slots)), range(u)))
            for f in itertools.product(*batch["options"]):
                groups[k][0] += 1
                turns = []
                for side in range(2):
                    stars = {}
                    for e in edges:
                        i, g = e
                        x = slots[i][side]
                        if not x:
                            t = f[i]
                            self.assertEqual(add(t, add(t, t)), 0)
                            vertex = (-1-i, min(g, add(g, t), add(g, add(t, t))))
                        else:
                            vertex = (x, add(g, f[i]) if side and slots[i][0] else g)
                        stars.setdefault(vertex, []).append(e)
                    self.assertEqual(len(stars)*2, table["size"])
                    self.assertTrue(all(len(star) == 3 for star in stars.values()))
                    turns.append({e: tuple(a for a in star if a != e)
                                  for star in stars.values() for e in star})

                def count(n, i):
                    seq = [(i, 0)]
                    for s in range(n):
                        seq = [a for e in seq for a in turns[s % 2][e]]
                    return seq.count((i, 0))

                has_clash = any(count(n, i) != count(n, j) for n, i, j in batch["tests"])
                self.assertEqual(has_clash, f not in certs)
                if has_clash:
                    continue
                w = certs.pop(f)
                if w["split"]:
                    groups[k][1] += 1
                    test = set(w["perm"])
                    self.assertTrue(set() < test < set(range(u)))
                    for moves in turns:
                        self.assertTrue(all((e[1] in test) == (a[1] in test)
                                            for e in edges for a in moves[e]))
                else:
                    groups[k][2] += 1
                    perm = w["perm"]
                    self.assertEqual(sorted(perm), list(range(u)))
                    for g, h in itertools.product(range(u), repeat=2):
                        self.assertEqual(perm[add(g, h)], add(perm[g], perm[h]))
                    image = {(i, g): (w["rows"][i], add(perm[g], w["shift"][i]))
                             for i, g in edges}
                    self.assertEqual(set(image.values()), set(edges))
                    for s in range(2):
                        for e in edges:
                            self.assertEqual({image[a] for a in turns[s][e]},
                                             set(turns[1-s][image[e]]))
            self.assertFalse(certs)
        self.assertEqual(groups, {9: [171, 6, 0], 33: [1632, 3, 30], 5: [3495, 1, 8]})
        by_id = {r["id"]: r for r in self.db["targets"]}
        for suffix in ("", "groups", "bases", "relabel", "pools", "anchor", "words", "filter",
                       "cyclic", "plane", "cycfive", "witness", "rest", "census", "all"):
            self.assertEqual(by_id["text-7.2-least" + suffix]["state"], "proved")

    def test_connected_gray_covers(self):
        data = self.db["grayLift"]
        loop = data["ring"]
        self.assertEqual(loop, [0, 27, 9, 37, 12, 30, 3, 36])
        self.assertEqual(len(set(loop)), 8)
        gray = self.db["semi"]["gray"]
        arcs = [(i, j+27) for i, row in enumerate(gray) for j, live in enumerate(row) if live]
        self.assertEqual(len(arcs), 81)
        self.assertEqual([p for p, size in data["sizes"]], [5, 7, 11, 13])
        for p, size in data["sizes"]:
            self.assertEqual(size, str(54*p**(len(arcs)-54+1)))
            self.assertTrue(all(p % i for i in range(2, p)))
            balance = dict.fromkeys(arcs, 0)
            seen = set()
            for n in range(8*p):
                x, y = loop[n % 8], loop[(n+1) % 8]
                key = (x, tuple(balance.values()))
                self.assertNotIn(key, seen)
                seen.add(key)
                self.assertEqual(balance[(0, 27)], ((n+7)//8) % p)
                change = [0]*54
                for (a, b), f in balance.items():
                    change[a] -= f
                    change[b] += f
                self.assertEqual([i % p for i in change], [((v == x) - (v == 0)) % p for v in range(54)])
                e = min(x, y), max(x, y)
                self.assertIn(e, balance)
                balance[e] = (balance[e] + (1 if x < y else -1)) % p
            self.assertFalse(any(balance.values()))
            self.assertEqual(len(seen), 8*p)
        by_id = {r["id"]: r for r in self.db["targets"]}
        for suffix in ("", "cover", "step", "transport", "above", "prime", "project", "frattini",
                       "return", "total", "count", "laps"):
            self.assertEqual(by_id["text-7.2-many" + suffix]["state"], "proved")

    def test_steiner_sat(self):
        self.assertEqual(len(self.db["satNet"]), 2)
        for index, example in enumerate(self.db["satNet"]):
            rows, answers = example["rows"], example["answers"]
            self.assertEqual(len(rows), 3 + index)
            self.assertEqual(len(answers), 8)
            sat = []
            for num, (w, hits) in enumerate(answers):
                self.assertEqual(w, [bool(num & bit) for bit in (4, 2, 1)])
                self.assertEqual(hits, [[j for j in range(3) if [j, w[j]] in row]
                                        for row in rows])
                if all(hits):
                    sat.append(num)
            self.assertEqual(sat, [] if index else [3, 4])
        self.assertEqual(next(t["state"] for t in self.db["targets"] if t["id"] == "text-2.6-steiner"), "proved")

    def test_hamilton_sat(self):
        self.assertEqual(len(self.db["tourLines"]), 2)
        states = {t["id"]: t["state"] for t in self.db["targets"]}
        for key in ["text-2.4-hamilton", "text-2.4-restricted", "text-2.6-steiner", "text-5.5-np"]:
            self.assertEqual(states[key], "proved")
        for idx, case in enumerate(self.db["tourLines"]):
            clauses = self.db["satNet"][idx]["rows"]
            paths, arcs = case["paths"], case["arcs"]
            n = len(clauses)
            size = n + 4 + 12 * (n + 1)
            self.assertEqual(len(arcs), size)
            self.assertEqual(len(paths), 8)
            expected = [set() for _ in range(size)]
            for j in range(4):
                lo = n + 4 + j * (n + 1) * 3
                hi = lo + (n + 1) * 3 - 1
                expected[n+j].update([lo, hi])
                for u in (lo, hi):
                    expected[u].add(n+(j+1)%4)
                for u in range(lo, hi):
                    expected[u].add(u+1)
                    expected[u+1].add(u)
                for i, row in enumerate(clauses):
                    for var, sign in row:
                        if var == j:
                            x = lo + i * 3 + 2
                            a, b = (x, x+1) if sign else (x+1, x)
                            expected[a].add(i)
                            expected[i].add(b)
            self.assertEqual(arcs, [sorted(row) for row in expected])
            for v, path in enumerate(paths):
                w, hits = self.db["satNet"][idx]["answers"][v]
                self.assertEqual(len(set(path)), len(path))
                self.assertEqual(path[0], n)
                self.assertEqual(set(range(size))-set(path), {i for i, h in enumerate(hits) if not h})
                self.assertEqual(len(path) == size, idx == 0 and v in (3, 4))
                for a, b in zip(path, path[1:] + path[:1]):
                    self.assertIn(b, arcs[a])
                for j, sign in enumerate(w + [True]):
                    lo = n + 4 + j * (n + 1) * 3
                    points = [u for u in path if lo <= u < lo + 3*(n+1)]
                    self.assertEqual(points, sorted(points, reverse=not sign))
                    for i, hit in enumerate(hits):
                        if hit and hit[0] == j:
                            self.assertEqual(path[path.index(i)-1], lo+3*i+(2 if sign else 3))

    def test_two_match_recoloring(self):
        case = self.db["twoMatch"]
        a = case["edges"]
        self.assertEqual(a, [[max(0, (x ^ y)-1) for y in range(8)] for x in range(8)])
        pairs = list(itertools.combinations(range(1, 7), 2))
        self.assertEqual([tuple(c["pair"]) for c in case["cases"]], pairs)
        for c in case["cases"]:
            t = c["table"]
            keep = [d for d in range(1, 7) if d not in c["pair"]]
            for i in range(8):
                self.assertEqual(t[i][i], i//2 + 1)
                self.assertEqual(len(set(t[i])), 8)
                for j in range(8):
                    self.assertEqual(t[i][j], t[j][i])
                    if i == j:
                        continue
                    if not a[i][j]:
                        self.assertEqual(t[i][j], 0)
                    elif a[i][j] in keep:
                        self.assertEqual(t[i][j], 5 + keep.index(a[i][j]))
                    else:
                        self.assertIn(t[i][j], set(range(1, 5)) - {i//2+1, j//2+1})

    def test_delayed_edges(self):
        example = self.db["delayed"]
        edges, vertices, base = example["links"], example["vertices"], example["base"]
        self.assertEqual(edges, [[2, 1], [4, 3], [5, 4], [6, 5], [7, 6],
                                 [0, 5], [1, 6], [2, 4], [3, 7]])
        self.assertEqual(vertices, [6, 7, 1, 7, 2, 3, 4, 5])
        self.assertEqual(base, [1, 2, 3, 4, 5, 6, 6, 6, 6])
        self.assertTrue(all(vertices[x] != vertices[y] for x, y in edges))
        inc = [[i for i, e in enumerate(edges) if x in e] for x in range(8)]
        self.assertTrue(all(len({base[i] for i in row}) == len(row) for row in inc))

        def fits(plan, bound):
            for x, row in enumerate(inc):
                painted = sum(plan[i] == 0 for i in row)
                outgoing = sum(plan[i] and edges[i][plan[i] - 1] == x for i in row)
                if painted > (vertices[x] != 6) or outgoing > (vertices[x] <= 6):
                    return False
                if len(row) - painted > bound + (vertices[x] <= 6):
                    return False
            return True

        for bound in (1, 2):
            plans = [p for p in itertools.product(range(3), repeat=9) if fits(p, bound)]
            self.assertEqual(len(plans), 6 if bound == 2 else 0)
            if bound == 2:
                self.assertEqual([tuple(s["arcs"]) for s in example["stages"]], plans)
        for stage in example["stages"]:
            painted = stage["colors"]
            self.assertEqual(len(painted), 9)
            for i, color in enumerate(painted):
                self.assertIn(color, (7, 8, 9) if stage["arcs"][i] else (6,))
            for x, row in enumerate(inc):
                self.assertEqual(len({vertices[x], *(painted[i] for i in row)}), len(row) + 1)

    def test_split_seven_critical_graphs(self):
        cases = self.db["splitSeven"]
        self.assertEqual(len(cases), 3)
        for i, case in enumerate(cases):
            edges = [[7, 8]] + [[x, 7 if x <= i else 8] for x in range(7)]
            edges.extend([x, y] for y in range(7) for x in range(y))
            self.assertEqual(case["edges"], edges)
            incident = [[j for j, e in enumerate(edges) if x in e] for x in range(9)]
            self.assertEqual(case["degree"], list(map(len, incident)))
            self.assertEqual(case["degree"], [7] * 7 + [2+i, 7-i])
            self.assertEqual(len(case["rows"]), 29)
            for j, row in enumerate(case["rows"]):
                self.assertEqual(row[j], 0)
                self.assertEqual(sorted(row), [0] + sorted(list(range(1, 8)) * 4))
                for star in incident:
                    self.assertEqual(len(set(row[t] for t in star)), len(star))
                if j == 0:
                    for (x, y), color in zip(edges[1:], row[1:]):
                        self.assertEqual(color, 1 + (x + (x if y >= 7 else y)) % 7)

    def test_triangles_at_each_edge(self):
        data = self.db["sixMap"]
        self.assertEqual(len(set(map(tuple, data["points"]))), 10)
        rows = data["rows"]
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0]["edges"][0], [0, 1])
        for k in ("edges", "ink"):
            self.assertEqual(rows[0][k][1:], rows[1][k])
        for d, case in enumerate(rows):
            edges, ink = case["edges"], case["ink"]
            self.assertEqual(len(edges), 24-d)
            self.assertEqual(len(ink), len(edges))
            self.assertEqual(set(ink), set(range(1, 7)))
            neighbors = [{x+y-t for x,y in edges if t in (x,y)} for t in range(10)]
            self.assertEqual(max(map(len, neighbors)), 6)
            for t in range(10):
                self.assertEqual(len({c for e,c in zip(edges,ink) if t in e}), len(neighbors[t]))
            common = [sorted(neighbors[x] & neighbors[y]) for x,y in edges]
            self.assertEqual(case["common"], common)
            self.assertEqual(case["number"], sum(len(u) > 1 for u in common))
            self.assertEqual(case["number"], 19 if d else 24)
            self.assertEqual([e for e,u in zip(edges,common) if len(u) < 2],
                             [[1,2], [2,0], [0,4], [1,4]] if d else [])

    def test_herschel_lower_bound(self):
        cases = self.db["shortPlane"]
        self.assertEqual([c["n"] for c in cases], list(range(5, 11)))
        expected = [(1,2,0), (2,6,0), (5,15,1), (12,51,7), (35,157,39), (110,663,198)]
        for case, counts in zip(cases, expected):
            n = case["n"]
            vertices = set(range(n))
            edges = {frozenset(e) for e in case["frame"]}
            self.assertEqual(edges, {frozenset((v, v+1)) for v in range(n-1)}
                             | {frozenset((1,n-1))})
            seen = [0,0,0]

            def audit(q, graph):
                if "tour" in q:
                    seen[1] += 1
                    walk = q["tour"]
                    self.assertEqual(walk[-1], walk[0])
                    self.assertEqual(sorted(walk[:-1]), list(range(n)))
                    self.assertTrue(all(frozenset(e) in graph for e in zip(walk, walk[1:])))
                elif "parts" in q:
                    seen[2] += 1
                    left, right = q["parts"]
                    self.assertEqual((len(left), len(right)), (3,3))
                    used = set()
                    for block in left + right:
                        group = set(block)
                        self.assertTrue(group and group <= vertices - used)
                        used.update(group)
                        marked = {block[0]}
                        while True:
                            step = {v for v in group - marked if any(
                                frozenset((v,w)) in graph for w in marked)}
                            if not step:
                                break
                            marked.update(step)
                        self.assertEqual(marked, group)
                    for a in left:
                        for b in right:
                            self.assertTrue(any(frozenset((v,w)) in graph for v in a for w in b))
                else:
                    seen[0] += 1
                    x, y = q["cut"]
                    self.assertTrue(x != y and {x,y} <= vertices)
                    a, b = q["left"], q["right"]
                    self.assertTrue(a and b and set(a).isdisjoint(b))
                    self.assertEqual(sorted(a+b), sorted(vertices - {x,y}))
                    choices = [[v,w] for v in a for w in b]
                    self.assertEqual(q["edges"], choices)
                    self.assertEqual(len(q["next"]), len(choices))
                    for e, sub in zip(choices, q["next"]):
                        self.assertNotIn(frozenset(e), graph)
                        audit(sub, graph | {frozenset(e)})

            audit(case["start"], edges)
            self.assertEqual(tuple(seen), counts)
            self.assertEqual(case["counts"], [seen[0], seen[1:]])

    def test_squared_rectangle_projections(self):
        orders = self.db["bands"]
        self.assertEqual([q["n"] for q in orders], [9,10,11,12,13])
        counts_by_order = [(2,8,16,8),(6,34,48,24),(22,154,176,88),(67,586,536,268),(217,2350,1736,858),(14,50,112,48)]
        for row, counts in zip([*orders,self.db["tenCases"]], counts_by_order, strict=True):
            n, forms, profiles, pairs = [row[k] for k in ("n","forms","profiles","pairs")]
            self.assertEqual((len(forms),len(profiles),len(pairs),len({p["rows"] for p in pairs})), counts)
            for p in profiles:
                self.assertEqual(len(p["lines"]), n)
                self.assertEqual(len({s for _,s in p["lines"]}), n)
                self.assertTrue(all(0 <= t < t+s <= p["h"] for t,s in p["lines"]))
                self.assertEqual(sum(s*s for t,s in p["lines"]), p["w"]*p["h"])
                self.assertNotEqual(p["w"], p["h"])
                for k in {t for t,s in p["lines"]} | {t+s for t,s in p["lines"]}:
                    self.assertEqual(sum(s for t,s in p["lines"] if t==k) -
                                     sum(s for t,s in p["lines"] if t+s==k),
                                     p["w"] if k==0 else (-p["w"] if k==p["h"] else 0))
            expected = {(i,j) for i,p in enumerate(profiles) for j,q in enumerate(profiles)
                        if p["w"]*q["w"] == p["h"]*q["h"] and
                        {s*q["h"] for _,s in p["lines"]} == {s*p["w"] for _,s in q["lines"]}}
            self.assertEqual(expected, {(v["rows"],v["cols"]) for v in pairs})
            for pair in pairs:
                y, x = profiles[pair["rows"]], profiles[pair["cols"]]
                target = forms[pair["form"]]
                self.assertEqual((x["h"],x["w"]), (y["w"], y["h"]))
                horizontal = {s:t for t,s in x["lines"]}
                drawn = []
                for b,s in y["lines"]:
                    a = horizontal[s]
                    if pair["swap"]:
                        a,b = b,a
                    if pair["lr"]:
                        a = target["w"]-a-s
                    if pair["ud"]:
                        b = target["h"]-b-s
                    drawn.append([a,b,s])
                self.assertEqual(sorted(drawn),sorted(target["tiles"]))
                used = set()
                for a,b,s in drawn:
                    self.assertTrue(0<=a<a+s<=target["w"] and 0<=b<b+s<=target["h"])
                    for c,d,t in used:
                        self.assertTrue(a+s<=c or c+t<=a or b+s<=d or d+t<=b)
                    used.add((a,b,s))
            for i in range(len(forms)):
                group = [v for v in pairs if v["form"]==i]
                self.assertEqual(len(group),8)
                self.assertEqual(len({(p["swap"],p["lr"],p["ud"]) for p in group}),8)

    def test_equal_frames_and_cut_tiles(self):
        row = next(row for row in self.db["bands"] if row["n"]==12)
        first, second = row["forms"][10:12]
        a, b = [{s for _,_,s in f["tiles"]} for f in (first,second)]
        self.assertEqual([(f["w"],f["h"]) for f in (first,second)],[(162,142)]*2)
        self.assertEqual((min(a),min(b),a&b),(3,1,{4,10,12,40}))
        self.assertNotIn((57,471),{(p["rows"],p["cols"]) for p in row["pairs"]})
        for i,w,h in [(57,162,142),(471,142,162)]:
            profile = row["profiles"][i]
            self.assertEqual((profile["w"],profile["h"]),(w,h))
        for n in self.db["bands"]:
            for index,form in enumerate(n["forms"]):
                data = form["tiles"]
                boxes = {}
                for (l,t,s),(x,y,d) in itertools.permutations(data,2):
                    r, b = x+d, y+d
                    if x<l or y<t or r<l+s or b<t+s:
                        continue
                    if not any(a==l and c+k==b for a,c,k in data):
                        continue
                    if not any(a+k==r and c==t for a,c,k in data):
                        continue
                    boxes[l,t,r,b] = [(a,c,k) for a,c,k in data if
                                      max(l,a)<min(r,a+k) and max(t,c)<min(b,c+k)
                                      and not (l<=a and a+k<=r and t<=c and c+k<=b)]
                self.assertEqual(boxes.pop((0,0,form["w"],form["h"])),[])
                if n["n"]==13 and index>=213:
                    self.assertEqual(boxes.pop((0,0,132,128)),[])
                self.assertTrue(all(boxes.values()))
                if n["n"]==12 and index==1:
                    self.assertEqual(set(boxes),{(31,0,58,41),(31,0,99,41),(31,27,58,41)})
                    for pieces in boxes.values():
                        self.assertEqual(pieces,[(32,40,12)])

    def test_nonsquare_catalogue(self):
        data = self.db["frameCases"]
        self.assertEqual([r["n"] for r in data], list(range(13,19)))
        counts = [213,744,2609,9016,31426,110381]
        codes = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
        self.assertEqual(sum(counts),154389)
        for row,total in zip(data,counts,strict=True):
            n = row["n"]
            extra = {17:1,18:4}.get(n,0)
            stride = 2*(n+2)+extra
            self.assertEqual(len(row["data"]),stride*total)
            for j in sorted({0,1,total//2,total-1, *{17:[22657],18:[75169]}.get(n,[])}):
                chunk = row["data"][j*stride:(j+1)*stride]
                high = sum(codes.index(v)<<(6*i) for i,v in enumerate(chunk[2*(n+2):]))
                numbers = []
                for i in range(n+2):
                    top = (high>>(2*i))&3 if i<2 else (high>>(i+2))&1
                    a,b = chunk[i*2:i*2+2]
                    numbers.append(4096*top+64*codes.index(a)+codes.index(b))
                w,h,*sizes = numbers
                self.assertTrue(0<h<w<16384)
                self.assertEqual(len(set(sizes)),n)
                self.assertGreater(min(sizes),0)
                self.assertEqual(sum(s*s for s in sizes),w*h)
                if n==18 and j==75169:
                    self.assertEqual((w,h,min(sizes)),(10925,6181,69))
        self.assertEqual(self.db["flows"]["tiling"]["counts"][0][-1],[18,110384])

    def test_square_catalogue(self):
        rows = self.db["squareCases"]
        self.assertEqual([r["n"] for r in rows], list(range(21, 32)))
        codes = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
        def get(row, i):
            stride = 2 * (row["n"] + 1)
            data = row["data"][i*stride:(i+1)*stride]
            return [64 * codes.index(a) + codes.index(b) for a, b in zip(data[::2], data[1::2])]
        counts = self.db["flows"]["tiling"]["counts"][1]
        self.assertEqual(sum(m for _, m in counts), 87809)
        for row, (n, m) in zip(rows, counts):
            self.assertEqual(row["n"], n)
            self.assertEqual(len(row["data"]), 2*(n+1)*m)
            self.assertLessEqual(set(row["data"]), set(codes))
            for k in (0, m//2, m-1):
                w, *sides = get(row, k)
                self.assertEqual(len(set(sides)), n)
                self.assertGreater(min(sides), 0)
                self.assertEqual(sum(s*s for s in sides), w*w)
        self.assertEqual(get(rows[0], 0)[0], 112)
        one, two = (get(rows[4], k) for k in (114, 124))
        self.assertEqual((one[0], two[0]), (540, 540))
        self.assertCountEqual(one, two)
        self.assertNotEqual(one, two)

    def test_all_perfect_rectangles_of_order_ten(self):
        data = self.db["tenCases"]
        self.assertEqual(data["n"], 10)
        simple, codes, families = [], set(), {}
        for i, f in enumerate(data["forms"]):
            w, h, tiles = f["w"], f["h"], f["tiles"]
            moment = sum(s*((2*x+s-w)**2+(2*y+s-h)**2) for x,y,s in tiles)
            codes.add(10**24*moment//(w+h)**3)
            families.setdefault((w,h,tuple(sorted(s for x,y,s in tiles))), []).append(i)
            boxes = []
            for mask in range(1, (1<<10)-1):
                if not mask & (mask-1):
                    continue
                parts = [tile for j,tile in enumerate(tiles) if (mask>>j)&1]
                width = max(x+s for x,_,s in parts)-min(x for x,_,_ in parts)
                height = max(y+s for _,y,s in parts)-min(y for _,y,_ in parts)
                if width*height == sum(s*s for _,_,s in parts):
                    self.assertNotEqual(width, height)
                    boxes.append((mask,width,height))
            if boxes:
                self.assertEqual(boxes, [(511,w-h,h)])
                self.assertEqual(tiles[-1], [w-h,0,h])
            else:
                simple.append(i)
        self.assertEqual(simple,[0,5,6,7,8,13])
        self.assertEqual(len(codes),14)
        self.assertEqual([f for f in families.values() if len(f)>1], [[1,2],[3,4],[9,10],[11,12]])

    def test_order_thirteen_classes(self):
        row = next(row for row in self.db["bands"] if row["n"]==13)
        a,b = row["forms"][4:6]
        self.assertEqual([(f["w"],f["h"]) for f in (a,b)],[(112,75)]*2)
        first, second = [{s:(x,y) for x,y,s in f["tiles"]} for f in (a,b)]
        self.assertEqual(first.keys(),second.keys())
        self.assertEqual({s for s in first if first[s]==second[s]}, {3,36,39})
        base = self.db["flows"]["tiling"]["figures"][0]
        for i,f in enumerate(row["forms"][213:]):
            self.assertEqual((f["w"],f["h"]),(261,259))
            inside = {(4*(x if i%2 else 33-x-s),4*(y if i>=2 else 32-y-s),4*s)
                      for x,y,s in base["pieces"]}
            tail = {tuple(t) for t in f["tiles"]} - inside
            self.assertEqual(len(tail),4)
            if i==0:
                others = tail
            self.assertEqual(tail,others)

    def test_counts_of_tile_coordinates(self):
        figures = self.db["flows"]["tiling"]["figures"]
        forms = next(d["forms"] for d in self.db["bands"] if d["n"]==13)
        for f,a,b,count in [(figures[0],6,6,9), (figures[1],13,11,21),
                            (forms[4],9,7,13), (forms[5],8,7,13)]:
            p = f.get("tiles") or f["pieces"]
            xs = {x for x,y,s in p}
            ys = {y for x,y,s in p}
            self.assertEqual((a,b,count),(len(xs)+1,len(ys)+1,len(p)))
            self.assertEqual(xs|{f["w"]},xs|{x+s for x,y,s in p})
            self.assertEqual(ys|{f["h"]},ys|{y+s for x,y,s in p})
            left = {min((x,s) for x,b0,s in p if b0==y)[1] for y in ys}
            top = {min((y,s) for a0,y,s in p if a0==x)[1] for x in xs}
            self.assertEqual(left&top,{s for x,y,s in p if x==y==0})
            self.assertEqual({s for x,y,s in p}-(left|top),{11} if a==8 else set())

    def test_rectangle_coordinate_pairs(self):
        models = self.db["axisCases"]
        self.assertEqual([v["forms"]["n"] for v in models], [14, 15, 16])
        codes = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
        for v,(simple,total) in zip(models, [(744,792),(2609,2873),(9016,10272)], strict=True):
            self.assertEqual(v["simple"],simple)
            n = v["forms"]["n"]
            data = v["forms"]["data"]
            stride = (n+2)*2
            self.assertEqual(len(data),stride*total)
            groups = set()
            for i,r,c in v["groups"]:
                self.assertGreater(r*c,1)
                self.assertLessEqual(i+r*c,total)
                self.assertTrue(i>=simple or i+r*c<=simple)
                self.assertFalse(groups.intersection(range(i,i+r*c)))
                groups.update(range(i,i+r*c))
                sides = set()
                for j in range(i,i+r*c):
                    t = data[j*stride:(j+1)*stride]
                    w,h,*row = [64*codes.index(a)+codes.index(b) for a,b in zip(t[::2],t[1::2],strict=True)]
                    self.assertEqual(len(set(row)),n)
                    self.assertEqual(sum(x*x for x in row),w*h)
                    sides.add((w,h,tuple(sorted(row))))
                self.assertEqual(len(sides),1)
            early = {5298,5299} if n==16 else set()
            self.assertEqual(groups,early | set(range(simple,total)))

    def test_rectangle_overlaps(self):
        for case in self.db["axisCases"]:
            n = case["forms"]["n"]
            expected = {16: [(3607,6,0,121,53),(5293,12,6,35,37),(7955,6,0,83,41)]}.get(n,[])
            self.assertEqual(len(case["bad"]),len(expected))
            for p,(j,a,b,x,y) in zip(case["bad"],expected,strict=True):
                self.assertEqual(p["slot"],j)
                tiles = p["tiles"]
                self.assertEqual(len(tiles),n)
                self.assertEqual(len({s for _,_,s in tiles}),n)
                self.assertEqual(sum(s*s for _,_,s in tiles),p["width"]*p["height"])
                for i in (a,b):
                    u,v,s = tiles[i]
                    self.assertTrue(u <= x < u+s and v <= y < v+s)

    def test_total_and_partite_tables(self):
        cases = [(2, 3), (3, 3), (4, 5), (5, 5), (6, 7), (6, 5), (8, 8),
                 (6, 4), (12, 9), (9, 7)]
        for g, ((n, k), a) in enumerate(zip(cases, self.db["totalTables"], strict=True)):
            self.assertEqual(len(a), n)
            self.assertEqual(set(itertools.chain.from_iterable(a)) - {0}, set(range(1, k + 1)))
            for i, row in enumerate(a):
                self.assertEqual(len(row), n)
                self.assertEqual(bool(row[i]), g < 7)
                self.assertEqual(len([c for c in row if c]), len(set(row) - {0}))
                for j in range(i):
                    self.assertEqual(row[j], a[j][i])
                    if g == 6:
                        linked = j != (0 if i <= 4 else 1) or i == 1
                    else:
                        m = [1, 1, 1, 1, 1, 3, 0, 2, 3, 3][g]
                        linked = i // m != j // m
                    self.assertEqual(bool(row[j]), linked)
                    if linked and g < 7:
                        self.assertNotEqual(row[i], a[j][j])

    def test_vizing(self):
        data = self.db["fan"]
        self.assertEqual(data["edges"], [[0, i] for i in range(1, 6)] + [[i, i + 5] for i in range(1, 6)])
        self.assertEqual(len(data["steps"]), 6)
        for t, row in enumerate(data["steps"]):
            self.assertEqual(len(row), 10)
            self.assertEqual([i for i, c in enumerate(row) if not c], [t] if t < 5 else [])
            for x in range(11):
                colors = [c for e, c in zip(data["edges"], row) if c and x in e]
                self.assertEqual(len(colors), len(set(colors)))
                self.assertLessEqual(set(colors), {1, 2, 3, 4, 5})
            if t < 5:
                nxt = row[:]
                nxt[t] = row[t + 1] if t < 4 else 5
                if t < 4:
                    nxt[t + 1] = 0
                self.assertEqual(nxt, data["steps"][t + 1])
        self.assertEqual(len(data["bundles"]), 5)
        for m, groups in enumerate(data["bundles"], 1):
            self.assertEqual(list(map(len, groups)), [m] * 3)
            self.assertEqual(sorted(itertools.chain.from_iterable(groups)), list(range(1, 3*m+1)))

    def test_edge_coloring(self):
        data = self.db["edgeColors"]
        for i, (pens, n, k, d) in enumerate(zip(data["pens"], [5, 10], [3, 4], [2, 3], strict=True)):
            edges = self.db["colors"][i]["edges"]
            self.assertEqual(len(edges), len(pens))
            self.assertEqual(set(pens), set(range(1, k + 1)))
            for x in range(n):
                incident = [c for e, c in zip(edges, pens) if x in e]
                self.assertEqual((len(incident), len(set(incident))), (d, d))
        slots = data["turns"]
        self.assertEqual([[len(a) for a in row] for row in slots],
                         [[2, 1, 0, 1], [1, 0, 2, 0], [0, 1, 1, 2]])
        for row in slots + list(zip(*slots)):
            times = list(itertools.chain.from_iterable(row))
            self.assertLessEqual(set(times), {1, 2, 3, 4})
            self.assertEqual(len(times), len(set(times)))

    def test_diagonal_coloring(self):
        d = self.db["diagonals"]
        self.assertEqual((len(d["points"]), len(d["edges"])), (6, 7))
        colors = [list(row) for row in itertools.product(range(1, 4), repeat=6)
                  if all(row[u] != row[v] for u, v in d["edges"])]
        self.assertEqual(d["rows"], colors)
        self.assertEqual(len(colors), 42)
        for i, j, count, triangles in ((0, 2, 24, 1), (1, 3, 30, 0)):
            self.assertEqual(sum(row[i] == row[j] for row in colors), count)
            keep = [v for v in range(6) if v != j]
            def f(v):
                return i if v == j else v
            merged = {frozenset([f(a), f(b)]) for a, b in d["edges"]}
            self.assertEqual(len(merged), 5)
            self.assertEqual(sum(all(frozenset(pair) in merged
                                     for pair in itertools.combinations(t, 2))
                                 for t in itertools.combinations(keep, 3)), triangles)

    def test_chromatic_polynomial(self):
        rows = self.db["pathColors"]
        self.assertEqual(len(rows), 5)
        for k, entries in enumerate(rows, 1):
            palette = range(1, k + 1)
            ordered = [list(c) for c in itertools.product(palette, repeat=4)
                       if all(x != y for x, y in zip(c, c[1:]))]
            self.assertEqual(entries, ordered)
            closed = sum(c[0] != c[3] for c in entries)
            self.assertEqual(len(entries), k * (k - 1)**3)
            self.assertEqual(closed, k * (k - 1) * (k*k - 3*k + 3))
            self.assertEqual(len(entries) - closed, k * (k - 1) * (k - 2))

    def test_kempe_components(self):
        d = self.db["kempe"]
        a, b = d["initial"], d["finished"]
        edges = d["edges"]
        self.assertEqual(len(d["points"]), len(a))
        self.assertEqual([v for u, v in edges if not u], [1, 2, 3, 4, 5])
        self.assertEqual(a[:6], [0, 1, 2, 3, 4, 5])
        self.assertTrue(all(a[u] != a[v] and b[u] != b[v] for u, v in edges))
        for i, j, target in ((1, 4, {1, 4, 6, 7}), (2, 3, {2, 8, 9})):
            component = {i}
            for _ in a:
                for u, v in edges:
                    if {u, v} & component and {a[u], a[v]} == {i, j}:
                        component.update([u, v])
            self.assertEqual(component, target)
        self.assertEqual(b, [2] + [5 - c if v in component else c
                                   for v, c in enumerate(a) if v])

    def test_monotone_blocks(self):
        blocks = self.db["kempe"]["blocks"]
        self.assertEqual(len(blocks), 5)
        for m, row in enumerate(blocks, 1):
            self.assertEqual(len(row), 5)
            for n, seq in enumerate(row, 1):
                self.assertEqual(sorted(seq), list(range(1, m*n + 1)))
                for sign, limit in ((1, m), (-1, n)):
                    lengths = []
                    for i, x in enumerate(seq):
                        lengths.append(1 + max((lengths[j] for j in range(i)
                                               if sign * (x - seq[j]) > 0), default=0))
                    self.assertEqual(max(lengths), limit)

    def test_hajos(self):
        data = self.db["hajos"]
        palette = data["colors"]
        self.assertEqual([len(row) for row in palette], [5] * 5)
        pos = [(i, shade) for i, row in enumerate(palette) for shade in row]
        self.assertEqual({x[1] for x in pos}, set(range(1, 14)))
        for (i, a), (j, b) in itertools.combinations(pos, 2):
            if a == b:
                self.assertIn((i - j) % 5, (1, 4))
        expected = {a for a in itertools.product(range(6), repeat=5) if sum(a) == 13}
        rows = data["cases"]
        self.assertEqual(len(rows), len(expected))
        self.assertEqual({tuple(r[:5]) for r in rows}, expected)
        for row in rows:
            groups = [i for i, n in enumerate(row[:5]) for _ in range(n)]
            gaps = sum((u - v) % 5 in (1, 4) for u, v in itertools.combinations(groups, 2))
            self.assertEqual(gaps, row[5])
        self.assertEqual(min(r[5] for r in rows), 15)
        self.assertEqual(max(r[5] for r in rows), 40)

    def test_vertex_colors(self):
        examples = self.db["colors"]
        self.assertEqual(len(examples), 4)
        for i, (n, m, k) in enumerate([(5, 5, 3), (10, 15, 3), (11, 20, 4), (12, 24, 4)]):
            data = examples[i]
            edges = data["edges"]
            adj = [set() for _ in range(n)]
            self.assertEqual(len(edges), m)
            for x, y in edges:
                self.assertNotEqual(x, y)
                self.assertNotIn(x, adj[y])
                adj[x].add(y)
                adj[y].add(x)
            for x, y in edges:
                self.assertFalse(adj[x] & adj[y])
            for name in ("paper", "greedy"):
                if name not in data:
                    continue
                c = data[name]
                self.assertEqual(len(c), n)
                self.assertEqual(set(c), set(range(1, k + 1)))
                self.assertTrue(all(c[x] != c[y] for x, y in edges))
                if name == "greedy":
                    for x, col in enumerate(c):
                        used = {c[y] for y in adj[x] if y < x}
                        self.assertEqual(col, min(set(range(1, k + 1)) - used))

            def possible(c):
                if len(c) == n:
                    return True
                x = max(set(range(n)) - c.keys(), key=lambda v: len(adj[v] & c.keys()))
                for col in set(range(1, k)) - {c[y] for y in adj[x] if y in c}:
                    if possible({**c, x: col}):
                        return True
                return False

            self.assertFalse(possible({0: 1}))
            if i == 2:
                self.assertEqual(len(data["trials"]), 5)
                self.assertEqual(set(data["corners"]) | set(data["twins"]), set(range(n)) - {7})
                self.assertEqual(set(data["twins"]), adj[7])
                for j, c in enumerate(data["trials"]):
                    t = data["twins"][j]
                    self.assertEqual(len(c), n)
                    self.assertEqual(c[7], 1)
                    self.assertEqual(c[data["corners"][j]], 1)
                    self.assertEqual([x for x in range(n) if not c[x]], [t])
                    self.assertEqual({c[x] for x in adj[t]}, {1, 2, 3})
                    self.assertTrue(all(c[x] != c[y] for x, y in edges))
                self.assertEqual(len(data["without"]), m)
                for j, c in enumerate(data["without"]):
                    self.assertEqual(len(c), n)
                    self.assertEqual(set(c), {1, 2, 3})
                    self.assertEqual([z for z, (x, y) in enumerate(edges) if c[x] == c[y]], [j])
                d = {10: 0}
                for x in range(n):
                    for v in [v for v in d if d[v] == x]:
                        for w in adj[v] - {0, 1}:
                            d.setdefault(w, x + 1)
                self.assertEqual([d[v] for v in range(2, n)], data["layer"][2:])
                self.assertEqual(data["paper"][3], 3)
                self.assertEqual(data["greedy"][3], 2)
            if i == 3:
                self.assertTrue(all(len(row) == 4 for row in adj))

    def test_salesman(self):
        examples = self.db["matching"]["sales"]
        self.assertEqual(len(examples), 3)
        vs = range(6)
        for idx, c in enumerate(examples):
            raw = [[0 if i == j else float("inf") for j in vs] for i in vs]
            for (x, y), v in c["edges"]:
                raw[x][y] = raw[y][x] = v
            d = [row[:] for row in raw]
            for k, i, j in itertools.product(vs, repeat=3):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
            self.assertEqual(d, c["d"])
            tree, match = c["T"], c["M"]
            reached = {0}
            for a, b in tree:
                self.assertNotEqual(a in reached, b in reached)
                self.assertEqual(d[a][b], min(d[i][j] for i in reached for j in set(vs) - reached))
                reached.update([a, b])
            self.assertEqual(reached, set(vs))
            self.assertEqual(sum(d[i][j] for i, j in tree), [8, 8, 122][idx])
            odd = [x for x in vs if sum(x in e for e in tree) % 2]
            self.assertEqual(sorted(itertools.chain.from_iterable(match)), odd)
            self.assertEqual(sum(d[i][j] for i, j in match), [4, 6, 72][idx])
            self.assertEqual(min(d[i][j] + d[k][l] for i, j, k, l in itertools.permutations(odd)),
                             [4, 6, 72][idx])
            orders = [(0, *p, 0) for p in itertools.permutations(range(1, 6))]
            def cost(path, weights):
                return sum(weights[i][j] for i, j in zip(path, path[1:]))
            best = min(cost(p, d) for p in orders)
            self.assertEqual(best, [12, 13, 192][idx])
            self.assertEqual(sorted(list(p) for p in orders if cost(p, d) == best),
                             sorted(o["path"] for o in c["opts"]))
            self.assertTrue(all(o["weight"] == best for o in c["opts"]))
            for walk, tour in c["euler"]:
                self.assertEqual(sorted(map(sorted, zip(walk, walk[1:]))), sorted(map(sorted, tree + match)))
                self.assertEqual(walk[0], walk[-1])
                self.assertEqual(list(dict.fromkeys(walk)) + [0], tour["path"])
                self.assertEqual(cost(tour["path"], d), tour["weight"])
                self.assertLessEqual(tour["weight"], cost(walk, d))
            if idx < 2:
                direct = [list(p) for p in orders if cost(p, raw) < float("inf")]
                self.assertCountEqual(direct, [c["direct"], c["direct"][::-1]])
                self.assertEqual(cost(c["direct"], raw), 13)
                self.assertEqual(set(c["route"]), set(vs))
                self.assertEqual(c["route"][0], c["route"][-1])
                self.assertEqual(cost(c["route"], raw), c["euler"][0][1]["weight"])
            else:
                self.assertEqual([s["weight"] for s in c["moves"]], [237, 210, 193, 192])
                for s in c["moves"]:
                    self.assertIn(tuple(s["path"]), orders)
                    self.assertEqual(s["weight"], cost(s["path"], d))
                for prev, nxt in zip(c["moves"], c["moves"][1:]):
                    p = prev["path"]
                    trials = [p[:i] + p[i:j][::-1] + p[j:] for i, j in itertools.combinations(range(1, 7), 2)]
                    self.assertIn(nxt["path"], trials)
                    self.assertEqual(min(cost(q, d) for q in trials), nxt["weight"])

    def test_job_sequences(self):
        data = self.db["matching"]["jobs"]
        self.assertEqual(len(data["tables"]), 3)
        for c, (best, count, preferred) in zip(data["tables"], [(5, 2, 32), (5, 1, 13), (3, 1, 1)]):
            t = c["board"]
            paths = {}
            for p in itertools.permutations(range(len(t))):
                moves = list(zip(p, p[1:]))
                paths[p] = [sum(t[x][y] for x, y in moves), all(t[x][y] <= t[y][x] for x, y in moves)]
            self.assertEqual(len(paths), len(c["routes"]))
            self.assertEqual(paths, {tuple(p): [v, b] for p, v, b in c["routes"]})
            self.assertEqual(min(x for x, _ in paths.values()), best)
            self.assertEqual(sum(int(v) for _, v in paths.values()), preferred)
            self.assertEqual(sorted(p for p, (k, _) in paths.items() if k == best), sorted(map(tuple, c["best"])))
            self.assertEqual(len(c["best"]), count)
        self.assertEqual(min(x for x, b in paths.values() if b), 4)
        t = data["tables"][0]["board"]
        self.assertEqual([sum(t[i][j] for i, j in zip(p, p[1:])) for p in data["book"]], [13, 21, 5, 5])
        self.assertEqual(set(map(tuple, data["book"][2:])), set(map(tuple, data["tables"][0]["best"])))
        cycle = dict(data["cycle"])
        self.assertEqual((len(cycle), len(set(cycle.values()))), (5, 5))
        self.assertEqual((cycle[1], cycle[4]), (4, 1))
        w = [[v if i != j else 5 for j, v in enumerate(row)] for i, row in enumerate(t)]
        self.assertEqual(data["switched"], [[5-v for v in row] for row in w])
        for k, (x, y) in enumerate(data["labels"]):
            slack = {(i, j): x[i]+y[j]-v for i, row in enumerate(data["switched"]) for j, v in enumerate(row)}
            self.assertGreaterEqual(min(slack.values()), 0)
            self.assertEqual({e for e, s in slack.items() if not s},
                             set(map(tuple, data["drawn"])) - (set() if k else {(1, 2)}))
        m = dict(data["actual"])
        self.assertEqual(sum(w[i][j] for i, j in m.items()), 8)
        self.assertEqual(m.pop(4), 1)
        p = data["book"][3]
        self.assertEqual(m, dict(zip(p, p[1:])))

    def test_stable_matching(self):
        data = self.db["matching"]["stable"]
        w = self.db["matching"]["assignment"]["cases"][0]["board"]
        self.assertEqual(len(data["pairs"]), 120)
        self.assertEqual(set(tuple(t["p"]) for t in data["pairs"]), set(itertools.permutations(range(5))))
        for c in data["pairs"]:
            p = c["p"]
            self.assertEqual(sum(w[i][j] for i, j in enumerate(p)), c["score"])
            both, either = set(), set()
            for i, z in itertools.product(range(5), repeat=2):
                j = p[z]
                a, b = w[i][j]-w[i][p[i]], w[i][j]-w[z][j]
                if min(a, b) > 0:
                    both.add((i, j))
                if min(a, b) >= 0 and max(a, b) > 0:
                    either.add((i, j))
            self.assertEqual(set(map(tuple, c["both"])), both)
            self.assertEqual(set(map(tuple, c["either"])), either)
            self.assertTrue(either)
        self.assertEqual([c["score"] for c in data["pairs"] if not c["both"]], [14]*8)
        tried, held = set(), {}
        self.assertEqual(len(data["run"]), 10)
        for (i, j), m in data["run"]:
            choices = [(a, b) for a in range(5) for b in range(5) if a not in held.values() and (a, b) not in tried]
            self.assertEqual(max(choices, key=lambda e: w[e[0]][e[1]]), (i, j))
            tried.add((i, j))
            if j not in held or w[held[j]][j] < w[i][j]:
                held[j] = i
            self.assertEqual(sorted((x, y) for y, x in held.items()), sorted(map(tuple, m)))
        self.assertEqual(held, {j: i for i, j in enumerate(data["result"])})

    def test_assignment_steps(self):
        data = self.db["matching"]["assignment"]
        results = [(4, 14), (18, 35), (5, 19), (5, 20), (30, 47), (0, 35)]
        self.assertEqual(len(data["cases"]), 6)
        for c, (lo, hi) in zip(data["cases"], results):
            w, a = c["board"], c["peak"]
            self.assertEqual(a, max(map(max, w)))
            scores = {p: sum(w[i][j] for i, j in enumerate(p)) for p in itertools.permutations(range(5))}
            self.assertEqual((min(scores.values()), max(scores.values())), (lo, hi))
            for k, goal, key in [(lo, "minimum", "low"), (hi, "maximum", "high")]:
                self.assertEqual(sorted(map(tuple, c[key])), sorted(p for p, z in scores.items() if z == k))
                z = [[a-v if key == "low" else v for v in row] for row in w]
                rows = c[goal]
                x, y = list(map(max, z)), [0]*5
                m = set()
                for t in rows:
                    self.assertEqual((x, y), (t["x"], t["y"]))
                    self.assertEqual(sorted(m), sorted(map(tuple, t["M"])))
                    self.assertTrue(all(len(set(v)) == len(m) for v in zip(*m)))
                    slack = {(i, j): x[i]+y[j]-z[i][j] for i in range(5) for j in range(5)}
                    self.assertGreaterEqual(min(slack.values()), 0)
                    self.assertTrue(all(slack[e] == 0 for e in m))
                    if t["alpha"]:
                        s, b = set(t["S"]), set(t["T"])
                        self.assertEqual(len(s), len(b)+1)
                        self.assertEqual({j for (i, j), v in slack.items() if i in s and not v}, b)
                        alpha = min(v for (i, j), v in slack.items() if i in s and j not in b)
                        self.assertEqual(alpha, t["alpha"])
                        for i in s:
                            x[i] -= alpha
                        for j in b:
                            y[j] += alpha
                    elif t["path"]:
                        path = list(map(tuple, t["path"]))
                        self.assertEqual(len(path) % 2, 1)
                        self.assertEqual(len(set(path)), len(path))
                        for i, e in enumerate(path):
                            self.assertEqual(slack[e], 0)
                            self.assertEqual(e in m, bool(i % 2))
                            if i:
                                self.assertEqual(path[i-1][i % 2], e[i % 2])
                        m ^= set(path)
                    else:
                        self.assertIs(t, rows[-1])
                self.assertEqual(len(m), 5)
                self.assertEqual(sum(x)+sum(y), sum(z[i][j] for i, j in m))
                self.assertEqual(sum(w[i][j] for i, j in m), k)
        b = data["cases"][-1]
        self.assertEqual(len(b["high"]), 10)
        self.assertTrue(all(all(b["board"][i][j] for i, j in enumerate(p)) for p in b["high"]))
        for i, p in enumerate(data["book"]):
            self.assertIn(p, data["cases"][0]["low" if i == 2 else "high"])

    def test_hungarian_search(self):
        cases = self.db["matching"]["hungarian"]
        self.assertEqual(len(cases), 5)
        for d, count in zip(cases, (4, 5, 5, 4, 5)):
            graph, log = d["graph"], d["log"]
            n, edges = graph["n"], graph["edges"]
            matching = set(log[0]["M"])
            for r, step in enumerate(log):
                self.assertEqual(set(step["M"]), matching)
                left = {edges[i][0] for i in matching}
                right = {edges[i][1]: i for i in matching}
                self.assertEqual(len(left), len(matching))
                self.assertEqual(len(right), len(matching))
                roots = sorted(set(range(n)) - left)
                seen, used = set(roots if d["many"] else roots[:1]), set()
                tracks = {x: [] for x in seen}
                for j, state in enumerate(step["states"]):
                    self.assertEqual(state, [sorted(seen), sorted(used)])
                    e = next((i for i, (x, y) in enumerate(edges) if x in seen and y not in used), None)
                    if e is None:
                        self.assertFalse(step["path"])
                        self.assertEqual(r, len(log) - 1)
                        self.assertEqual(j, len(step["states"]) - 1)
                        self.assertEqual(len(seen) - len(used), len(roots) if d["many"] else min(len(roots), 1))
                        break
                    x, y = edges[e]
                    if y not in right:
                        self.assertEqual(step["path"], tracks[x] + [e])
                        self.assertEqual(j, len(step["states"]) - 1)
                        matching ^= set(step["path"])
                        self.assertEqual(len(matching), len(left) + 1)
                        break
                    z = edges[right[y]][0]
                    self.assertNotIn(z, seen)
                    seen.add(z)
                    used.add(y)
                    tracks[z] = tracks[x] + [e, right[y]]
                else:
                    self.fail("missing search state")
            self.assertEqual(len(matching), count)
            self.assertFalse(log[-1]["path"])
            if d["many"]:
                self.assertEqual(n - len(seen) + len(used), count)
                for side in (0, 1):
                    deg = [sum(e[side] == v for e in edges) for v in range(n)]
                    self.assertEqual(max(deg), 3)
                    self.assertTrue({v for v in range(n) if deg[v] == 3} <= {edges[i][side] for i in matching})
        self.assertEqual(cases[0]["log"][-1]["states"][-1], [[0, 2, 3], [1, 2]])
        self.assertEqual([s["path"] for s in cases[1]["log"]], [[0, 9, 1], [2], []])
        self.assertEqual(cases[-1]["graph"], cases[-2]["graph"])

    def test_matching_symmetric_difference(self):
        d = self.db["matching"]["difference"]
        edges = d["graph"]["edges"]
        m, n = set(d["M"]), set(d["graph"]["matching"])
        self.assertEqual([edges[i] for i in m & n], [[2, 0]])
        self.assertEqual(m ^ n, set(d["path"] + d["cycle"]))
        self.assertEqual([edges[i] for i in d["path"]], [[4, 3], [1, 3], [1, 1]])
        self.assertEqual([edges[i] for i in d["cycle"]], [[0, 4], [3, 4], [3, 2], [0, 2]])
        self.assertEqual(m ^ set(d["path"]), set(d["flipped"]))
        for matching in [m, n, d["flipped"]]:
            for j in (0, 1):
                self.assertEqual(len({edges[i][j] for i in matching}), len(matching))
        self.assertEqual(len(d["flipped"]), 5)

    def test_latin_completions(self):
        boards = self.db["matching"]["latin"]
        given = [[1, 2, 3, 4, 5], [3, 4, 2, 5, 1], [5, 1, 4, 2, 3]]
        alphabet = set(range(1, 6))
        pairs = [list(alphabet - set(c)) for c in zip(*given)]
        options = {tuple(zip(*columns)) for columns in itertools.product(*(
            itertools.permutations(pair) for pair in pairs
        )) if all(set(row) == alphabet for row in zip(*columns))}
        self.assertEqual(len(boards), 4)
        self.assertEqual(len(options), 4)
        self.assertEqual({tuple(map(tuple, b[3:])) for b in boards}, options)
        for board in boards:
            self.assertEqual(board[:3], given)

    def test_distinct_sources(self):
        arcs = self.db["matching"]["twoArcs"]
        self.assertEqual(arcs, [[0, 1], [2, 3]])
        V = set(range(4))
        def reached(x):
            near = {x} | {b for a, b in arcs if a == x}
            return near | {b for a, b in arcs if a in near}
        solutions = []
        for n in range(1, 5):
            for S in itertools.combinations(V, n):
                if any(a in S and b in S for a, b in arcs):
                    continue
                targets = V - set(S)
                self.assertFalse(any(targets <= reached(x) for x in S))
                if targets <= set.union(*(reached(x) for x in S)):
                    solutions.append(S)
        self.assertEqual(solutions, [(0, 2)])

    def test_cartesian_domination(self):
        torus = self.db["matching"]["torus"]
        points = set(itertools.product(range(4), repeat=2))
        coverage = {}
        for i, j in points:
            near = list(map(tuple, torus["points"][i][j]))
            self.assertEqual(near[0], (i, j))
            coverage[i, j] = set(near)
            self.assertEqual(coverage[i, j], {((i+a) % 4, (j+b) % 4)
                             for a, b in [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]})
        S = set(map(tuple, torus["solution"]))
        self.assertEqual(len(S), 4)
        self.assertEqual(set.union(*(coverage[v] for v in S)), points)
        self.assertTrue(all(set.union(*(coverage[v] for v in t)) != points
                            for t in itertools.combinations(points, 3)))

    def test_independence_and_complement(self):
        w = self.db["matching"]["wheel"]
        edges = list(map(set, w["edges"]))
        self.assertEqual(len(edges), 10)
        points = set(range(6))
        independent = [set(a) for n in range(1, 7) for a in itertools.combinations(points, n)
                       if not any(e <= set(a) for e in edges)]
        maximal = [s for s in independent if not any(s < t for t in independent)]
        self.assertEqual([len(s) for s in maximal], [1, 2, 2, 2, 2, 2])
        self.assertEqual(w["sets"], [[0], [1, 3]])
        for s in map(set, w["sets"]):
            self.assertIn(s, maximal)
            self.assertTrue(all(e & (points - s) for e in edges))

    def test_matching_extension(self):
        d = self.db["matching"]["completion"]
        self.assertEqual((len(d["edges"]), len(d["M"])), (7, 4))
        def points(a):
            return {v for i in a for v in d["edges"][i]}
        self.assertEqual(len(points(d["M"])), 8)
        self.assertEqual(set(d["U"]), set(range(10)) - points(d["M"]))
        self.assertFalse(any(len(points(a)) == 10 for a in itertools.combinations(range(7), 5)))
        self.assertEqual([list(a) for a in itertools.combinations(range(7), 6) if len(points(a)) == 10],
                         d["covers"])

    def test_longer_cycle(self):
        rows = self.db["matching"]["change"]
        self.assertEqual(len(rows), 6)
        for j, (edges, (old, new)) in enumerate(rows, 2):
            self.assertEqual(set(old) - set(new), {0, j})
            self.assertEqual(set(new) - set(old), {9, 10, 11, 12})
            for n, cycle in ((9, old), (11, new)):
                path = [0]
                for e in cycle:
                    u, v = edges[e]
                    self.assertIn(path[-1], (u, v))
                    path.append(u + v - path[-1])
                self.assertEqual((len(path), path[-1]), (n + 1, 0))
                self.assertEqual(set(path), set(range(n)))

    def test_barrier_example(self):
        data = self.db["matching"]["barrier"]
        edges = {tuple(sorted(e)) for triangle in data for row in triangle for e in row}
        self.assertEqual(len(edges), 36)
        choices = set()
        for order in itertools.permutations(range(3)):
            for pick in itertools.product(range(3), repeat=3):
                selected = [data[i][j][r] for i, j in enumerate(pick) for r in [0, 1 + order[i]]]
                self.assertEqual(sorted(v for e in selected for v in e), list(range(12)))
                choices.add(frozenset(tuple(sorted(e)) for e in selected))
        def perfect(rest):
            if not rest:
                yield frozenset()
                return
            v = min(rest)
            for e in edges:
                if v in e and set(e) <= rest:
                    for smaller in perfect(rest - set(e)):
                        yield smaller | {e}
        self.assertEqual(len(choices), 162)
        self.assertEqual(choices, set(perfect(set(range(12)))))

    def test_perfect_matching_intersections(self):
        d = self.db["matching"]["petersen"]
        edges = d["edges"]
        def perfect(m):
            return sorted(v for e in m for v in edges[e]) == list(range(10))
        chosen = {tuple(m) for m in d["chosen"]}
        self.assertEqual(len(edges), 15)
        self.assertEqual(len(chosen), 6)
        self.assertEqual(chosen, {m for m in itertools.combinations(range(15), 5) if perfect(m)})
        for a, b in itertools.combinations(chosen, 2):
            self.assertEqual(len(set(a) & set(b)), 1)

    def test_figure57(self):
        d = self.db["matching"]["cover"]
        for i, cover in enumerate(d["sets"]):
            n = 8 if i < 2 else 5
            edges = d["edges"] if i < 2 else [(j, (j + 1) % n) for j in range(n)]
            covers = [set(c) for k in range(n + 1) for c in itertools.combinations(range(n), k)
                      if all(a in c or b in c for a, b in edges)]
            self.assertIn(set(cover), covers)
            self.assertFalse(any(c < set(cover) for c in covers))
            self.assertEqual(len(covers[0]), 3)
            self.assertEqual(len(cover), 4 if i == 0 else 3)
        self.assertEqual(len({v for i in d["matching"] for v in d["edges"][i]}), 6)

    def test_domino_packing(self):
        boards = self.db["matching"]["boards"]
        self.assertEqual([b["n"] for b in boards], [4, 8, 8])
        for i, d in enumerate(boards):
            n = d["n"]
            missing = {n - 1, n * (n - 1)} if i == 2 else {0, n * n - 1}
            self.assertEqual(d["cells"], sorted(set(range(n * n)) - missing))
            colors = [sum((v // n + v % n) % 2 == k for v in d["cells"]) for k in range(2)]
            self.assertEqual(abs(colors[0] - colors[1]), 2)
            self.assertEqual(len(d["tiles"]), min(colors))
            remaining = set(d["cells"])
            for u, v in d["tiles"]:
                self.assertEqual(abs(u // n - v // n) + abs(u % n - v % n), 1)
                remaining.remove(u)
                remaining.remove(v)
            self.assertEqual(len(remaining), 2)
            self.assertEqual(len({(x // n + x % n) % 2 for x in remaining}), 1)

    def test_hall_matching_and_cover(self):
        diagrams = self.db["matching"]["hall"]
        self.assertEqual(len(diagrams), 4)
        for d, k in zip(diagrams, (4, 5, 5, 4)):
            n, m, edges = d["n"], d["m"], d["edges"]
            self.assertEqual(len(edges), len(set(map(tuple, edges))))
            self.assertTrue(all(0 <= x < n and 0 <= y < m for x, y in edges))
            selected = [edges[i] for i in d["matching"]]
            self.assertEqual(len(selected), k)
            self.assertTrue(all(len(set(col)) == k for col in zip(*selected)))
            counts = []
            for mask in range(1 << n):
                left = {x for x in range(n) if mask & (1 << x)}
                nbr = {y for x, y in edges if x in left}
                counts.append(n - len(left) + len(nbr))
                if left == set(d["S"]):
                    self.assertEqual(nbr, set(d["neighbors"]))
                    self.assertEqual(counts[-1], k)
            self.assertEqual(min(counts), k)

    def test_tutte_counterexample_and_factorization(self):
        edges = self.db["matching"]["cubic"]
        self.assertEqual(len(edges), 24)
        graph = {v: {w for e in edges if v in e for w in e if v != w} for v in range(16)}
        self.assertTrue(all(len(ns) == 3 for ns in graph.values()))
        unseen, orders = set(range(1, 16)), []
        while unseen:
            part = {unseen.pop()}
            todo = list(part)
            while todo:
                new = unseen.intersection(graph[todo.pop()])
                unseen -= new
                part.update(new)
                todo.extend(new)
            orders.append(len(part))
        self.assertEqual(orders, [5, 5, 5])
        rounds = self.db["matching"]["rounds"]
        self.assertEqual([(a, b) for a, b, _ in rounds], list(itertools.combinations(range(6), 2)))
        for i in range(5):
            pairs = [(a, b) for a, b, r in rounds if i == r]
            self.assertEqual(sorted(v for pair in pairs for v in pair), list(range(6)))
            self.assertIn((i, 5), pairs)
            self.assertTrue(all((a + b - 2*i) % 5 == 0 for a, b in pairs if b != 5))

    def test_squared_rectangles(self):
        data = self.db["flows"]["tiling"]
        spec = [(33, 32, 9), (112, 112, 21), (69, 61, 9), (4205, 4205, 55),
                (608, 608, 26), (503, 503, 25), (820, 504, 14), (820, 504, 16),
                (154, 154, 22), (253, 253, 24)]
        examples = data["figures"] + data["seeds"]
        self.assertEqual(len(examples), len(spec))
        for item, (w, h, n) in zip(examples, spec):
            tiles = item["pieces"]
            self.assertEqual((item["w"], item["h"], len(tiles)), (w, h, n))
            self.assertEqual(len({s for _, _, s in tiles}), n)
            self.assertEqual(sum(s*s for _, _, s in tiles), w*h)
            for x, y, s in tiles:
                self.assertTrue(0 <= x < x+s <= w and 0 <= y < y+s <= h)
            for (x, y, s), (u, v, t) in itertools.combinations(tiles, 2):
                self.assertTrue(x+s <= u or u+t <= x or y+s <= v or v+t <= y)
        self.assertEqual([p[0] for p in data["counts"][0]], list(range(9, 19)))
        self.assertEqual([p[0] for p in data["counts"][1]], list(range(21, 32)))

    def test_triangle_and_cube_descent(self):
        for shape in ("Equilateral", "Cube"):
            for result in ("impossible", "no_perfect", "equal_sides"):
                name = f"Xu.Dissection.{shape}.{result}"
                self.assertEqual(self.db["declarations"][name]["kind"], "theorem")
        square = self.db["flows"]["tiling"]["figures"][1]
        pieces = square["pieces"]
        x, y, size = min(pieces, key=lambda tile: tile[-1])
        self.assertEqual((x, y, size), (63, 50, 2))
        self.assertTrue(0 < x < square["w"]-size and 0 < y < square["h"]-size)
        for dx, dy, side in ((-1, 0, 9), (size, 0, 17), (0, -1, 15), (0, size, 7)):
            heights = [s for a, b, s in pieces if a <= x+dx < a+s and b <= y+dy < b+s]
            self.assertEqual(heights, [side])
            self.assertGreater(side, size)

    def test_rectangle_currents(self):
        data = self.db["flows"]["tiling"]
        for j, line in enumerate(data["lines"]):
            rect = data["figures"][0 if j else 2]
            f, p, edges = line["amounts"], line["p"], line["ends"]
            n = j+1
            self.assertEqual(sorted(line["order"]), list(range(9)))
            self.assertEqual(sum(f[i] for i, (v, _) in enumerate(edges) if v == 0), n*rect["w"])
            for i, (_, y, s) in zip(line["order"], rect["pieces"]):
                a, b = edges[i]
                self.assertEqual((p[a], p[b], f[i]), (n*(rect["h"]-y), n*(rect["h"]-y-s), n*s))
            incidence = [[(1 if a == i else 0) - (1 if b == i else 0)
                          for a, b in edges] for i in range(6)]
            for i, row in enumerate(incidence):
                net = sum(t*u for t, u in zip(row, f))
                self.assertEqual(net, n*rect["w"]*(1 if i == 0 else -1 if p[i] == 0 else 0))
            if j:
                self.assertEqual(line["K"], [incidence[i] for i in [0, 1, 5, 3, 4]])
                self.assertEqual(len(line["C"]), 4)
                for row in line["C"]:
                    self.assertEqual(sum(t*u for t, u in zip(row, f)), 0)
                    for r in incidence:
                        self.assertEqual(sum(t*u for t, u in zip(row, r)), 0)

    def test_minimum_rectangle(self):
        records = self.db["flows"]["tiling"]["candidates"]
        found = {}
        for edges, positions in records:
            n = len(positions)
            self.assertNotEqual(positions[0], positions[-1])
            diffs = [positions[b]-positions[a] for a, b in edges]
            self.assertLess(len(set(diffs)), len(diffs))
            for v in range(1, n-1):
                self.assertEqual(sum((int(a == v)-int(b == v))*d
                                     for (a, b), d in zip(edges, diffs)), 0)
            key = (n, tuple(sorted(map(tuple, edges))))
            self.assertNotIn(key, found)
            found[key] = positions
        expected = set()
        for n in range(3, 7):
            arcs = list(itertools.combinations(range(n), 2))
            for size in range(2, 9):
                for edges in itertools.combinations(arcs, size):
                    if all(any(a == v for a, _ in edges) and any(b == v for _, b in edges)
                           and sum(v in e for e in edges) >= 3 for v in range(1, n-1)):
                        expected.add((n, edges))
        self.assertEqual(len(expected), 63)
        self.assertEqual(set(found), expected)

    def test_zero_current(self):
        case = self.db["flows"]["tiling"]["zero"]
        rect = case["square"]
        self.assertEqual((rect["w"], rect["h"]), (2, 2))
        self.assertEqual(sorted(rect["pieces"]), [[i, j, 1] for i in range(2) for j in range(2)])
        self.assertEqual(case["order"], [i for i, f in enumerate(case["amounts"]) if f])
        self.assertEqual(case["ends"][-1], [2, 3])
        self.assertEqual(case["amounts"][-1], 0)
        for i, (a, b) in enumerate(case["ends"]):
            self.assertEqual(case["p"][a] - case["p"][b], case["amounts"][i])
        for (_, y, side), i in zip(rect["pieces"], case["order"]):
            self.assertEqual([2-y, side], [case["p"][case["ends"][i][0]], case["amounts"][i]])

    def test_fleury_choices(self):
        data = self.db["flows"]["post"]["fleury"]
        edges, steps = data["ends"], data["steps"]
        self.assertEqual(len(edges), len(steps))
        self.assertEqual(len(steps), len(data["choices"]))
        at, left = 0, set(range(len(edges)))
        for (edge, rev), options in zip(steps, data["choices"]):
            incident = sorted(i for i in left if at in edges[i])
            self.assertEqual(incident, [i for i, _, _ in options])
            for i, detour, valid in options:
                reached = {at}
                for _ in range(6):
                    for j in left - {i}:
                        if reached.intersection(edges[j]):
                            reached.update(edges[j])
                self.assertEqual(detour, reached.issuperset(edges[i]))
                self.assertEqual(valid, detour or len(incident) == 1)
            self.assertEqual(edge, next(i for i, _, a in options if a))
            left.remove(edge)
            self.assertEqual(edges[edge][rev], at)
            at = edges[edge][1-rev]
        self.assertEqual(at, 0)
        self.assertFalse(left)

    def test_guan_cycles(self):
        data = self.db["flows"]["post"]["guan"]
        edges, w, price = data["ends"], data["w"], data["price"]
        at, used = 0, []
        for i, rev in data["steps"]:
            self.assertEqual(edges[i][rev], at)
            at = edges[i][1-rev]
            used.append(i)
        self.assertEqual(at, 0)
        extra = set(data["extra"])
        self.assertEqual(sorted(used), sorted([*range(11), *extra]))
        self.assertEqual(sum(w[i] for i in used), 37)
        self.assertEqual(sum(w[i] for i in extra), price[5]-price[0])
        for i, (x, y) in enumerate(edges):
            self.assertLessEqual(abs(price[y]-price[x]), w[i])
        neighbors = [[] for _ in range(6)]
        for i, (a, b) in enumerate(edges):
            neighbors[a].append((i, b))
            neighbors[b].append((i, a))
        self.assertEqual([i for i, row in enumerate(neighbors) if len(row) % 2], [0, 5])
        found = set()

        def extend(first, u, vertices, path):
            for i, v in neighbors[u]:
                if v == first and len(path) >= 2:
                    found.add(frozenset(path + [i]))
                elif v > first and v not in vertices:
                    extend(first, v, vertices | {v}, path + [i])

        for i in range(6):
            extend(i, i, {i}, [])
        self.assertEqual(len(data["cycles"]), 38)
        self.assertEqual(len(found), 38)
        self.assertEqual(found, set(map(frozenset, data["cycles"])))
        for c in found:
            self.assertLessEqual(2 * sum(w[i] for i in c & extra), sum(w[i] for i in c))

    def test_postman_tours(self):
        data = self.db["flows"]["post"]
        for name, length, cost in [
            ("book", 15, 0), ("exercise", 10, 0), ("balance", 15, 44), ("extra", 19, 37)
        ]:
            d = data[name]
            ends, order = d["ends"], d["tour"]
            self.assertEqual(len(order), length)
            self.assertEqual(set(order), set(range(len(ends))))
            self.assertEqual(ends[order[0]][0], 0)
            self.assertEqual(ends[order[-1]][1], 0)
            for a, b in zip(order, order[1:]):
                self.assertEqual(ends[a][1], ends[b][0])
            if not cost:
                self.assertEqual(len(order), len(ends))
                seen = set()
                for i in reversed(order):
                    if i in d["tree"]:
                        for j, (_, v) in enumerate(ends):
                            if v == ends[i][1] and j != i:
                                self.assertIn(j, seen)
                    seen.add(i)
                reached = {0}
                for _ in d["tree"]:
                    reached.update(v for j, (u, v) in enumerate(ends) if j in d["tree"] and u in reached)
                self.assertEqual(reached, set(range(5)))
                self.assertEqual(len(d["tree"]), 4)
                continue
            w, pi, copies = d["w"], d["price"], d["copies"]
            self.assertEqual(sum(w[i] for i in order), cost)
            self.assertEqual([order.count(i)-1 for i in range(len(ends))], copies)
            rho = [0]*len(pi)
            for i, (u, v) in enumerate(ends):
                rho[u] -= 1
                rho[v] += 1
                self.assertGreater(w[i], 0)
                self.assertLessEqual(pi[v]-pi[u], w[i])
                if copies[i]:
                    self.assertEqual(pi[v]-pi[u], w[i])
            self.assertEqual(rho, d["rho"])
            self.assertEqual(sum(w)-sum(x*y for x, y in zip(rho, pi)), cost)
        self.assertEqual(data["book"]["tour"], list(reversed(range(15))))
        sample = data["balance"]
        used = sum(data["paths"], [])
        self.assertEqual([used.count(i) for i in range(9)], sample["copies"])
        self.assertEqual([sum(sample["w"][i] for i in p) for p in data["paths"]], [8, 6, 2])

    def test_minimum_cost_runs(self):
        examples = self.db["flows"]["prices"]
        for key, value, price in [("example", 8, 56), ("a", 11, 55), ("b", 3, 10)]:
            d = examples[key]
            ends, c, b, pi = (d[k] for k in ("ends", "c", "b", "potential"))
            n = len(pi)
            free = set(d["free"])
            self.assertEqual(free, set(range(2, 11)) if key == "b" else set())
            cuts = [{0, *(i + 1 for i in range(n - 2) if mask >> i & 1)}
                    for mask in range(1 << (n - 2))]
            self.assertEqual(min(sum(float("inf") if i in free else c[i]
                                     for i, (a, z) in enumerate(ends) if a in s and z not in s)
                                 for s in cuts), value)
            for mode in ["successive", "klein"] + (["book"] if key == "example" else []):
                series = d[mode]
                self.assertTrue(series)
                self.assertEqual(series[0]["value"], 0 if mode == "successive" else value)
                for k, step in enumerate(series):
                    f, path = step["f"], step["path"]
                    net = [0] * n
                    self.assertEqual(len(f), len(ends))
                    for i, (a, z) in enumerate(ends):
                        self.assertTrue(0 <= f[i] <= c[i])
                        net[a] += f[i]
                        net[z] -= f[i]
                    self.assertEqual(net, [step["value"]] + [0] * (n - 2) + [-step["value"]])
                    self.assertEqual(step["cost"], sum(x * w for x, w in zip(f, b)))
                    if k == len(series) - 1:
                        self.assertEqual((step["value"], step["cost"], path), (value, price, []))
                        for i, (a, z) in enumerate(ends):
                            if f[i] < c[i] or i in free:
                                self.assertLessEqual(pi[z] - pi[a], b[i])
                            if f[i] > 0:
                                self.assertGreaterEqual(pi[z] - pi[a], b[i])
                        continue
                    self.assertTrue(path)
                    self.assertEqual(len({i for i, r in path}), len(path))
                    gain, rate = step["gain"], step["rate"]
                    self.assertGreater(gain, 0)
                    self.assertEqual(gain, min(f[i] if r else c[i] - f[i] for i, r in path))
                    self.assertEqual(rate, sum(-b[i] if r else b[i] for i, r in path))
                    v = [ends[path[0][0]][path[0][1]]]
                    updated = f.copy()
                    for i, r in path:
                        self.assertEqual(ends[i][r], v[-1])
                        v.append(ends[i][1-r])
                        updated[i] += -gain if r else gain
                    if mode == "successive":
                        self.assertEqual((v[0], v[-1]), (0, n-1))
                        self.assertEqual(len(set(v)), len(v))
                        dist = [(float("inf"), 0)] * n
                        dist[0] = (0, 0)
                        for _ in range(n-1):
                            for i, (a, z) in enumerate(ends):
                                if f[i] < c[i] or i in free:
                                    dist[z] = min(dist[z], (dist[a][0]+b[i], dist[a][1]+1))
                                if f[i]:
                                    dist[a] = min(dist[a], (dist[z][0]-b[i], dist[z][1]+1))
                        self.assertEqual((rate, len(path)), dist[-1])
                    else:
                        self.assertEqual(v[0], v[-1])
                        self.assertLess(rate, 0)
                    self.assertEqual(updated, series[k+1]["f"])
                    self.assertEqual(step["cost"] + gain * rate, series[k+1]["cost"])
        d = examples["example"]
        self.assertEqual(d["book"][0]["path"], [[7, 1], [10, 0], [11, 1], [8, 1]])
        self.assertNotEqual(d["book"][-1]["f"], d["klein"][-1]["f"])
        self.assertEqual([s["cost"] for s in examples["a"]["klein"]], [71, 66, 60, 55])
        self.assertEqual(len(examples["b"]["klein"]), 1)

    def test_augmentation_orders(self):
        from decimal import Decimal, localcontext

        def advance(ends, cap, f, path):
            vertices, amount = [0], None
            for i, back in path:
                self.assertEqual(vertices[-1], ends[i][back])
                vertices.append(ends[i][1-back])
                slack = f[i] if back else cap[i] - f[i]
                amount = slack if amount is None else min(amount, slack)
            self.assertEqual(vertices[-1], 7)
            self.assertEqual(len(set(vertices)), len(vertices))
            self.assertGreater(amount, 0)
            for i, back in path:
                f[i] += amount * (1 - 2 * back)
            return amount

        data = self.db["flows"]["labelling"]["alternating"]
        for case in data["cases"]:
            m, c = case["m"], case["c"]
            self.assertEqual(c, [m] * 8 + [1, 1])
            for fast in (False, True):
                fs, paths = (case["fast"], case["paths"]) if fast else (
                    data["slow"][:2*m+1], data["paths"] * m)
                f = [0] * 10
                self.assertEqual(len(paths), 2 if fast else 2*m)
                self.assertEqual(fs[0], f)
                for j, path in enumerate(paths):
                    gain = advance(data["ends"], c, f, path)
                    self.assertEqual((gain, f), (m if fast else 1, fs[j+1]))
                self.assertEqual(f, [m] * 8 + [0, 0])
        d = self.db["flows"]["labelling"]["endless"]
        with localcontext() as ctx:
            ctx.prec = 85
            r = (Decimal(5).sqrt() - 1) / 2
            eps = Decimal("1e-54")
            cap = [Decimal(1), r, Decimal(1)] + [Decimal(6)] * 13 + [Decimal(10)]
            best, f = d["best"], [Decimal(0)] * len(cap)
            self.assertEqual(len(d["ends"]), len(cap))
            net = [0] * 8
            for i, (u, v) in enumerate(d["ends"]):
                self.assertTrue(0 <= best[i] <= cap[i])
                net[u] += best[i]
                net[v] -= best[i]
            self.assertEqual(net, [28] + [0] * 6 + [-28])
            self.assertEqual(sum(cap[i] for i, (u, _) in enumerate(d["ends"]) if u == 0), 28)
            total = Decimal(0)
            for j in range(90):
                gain = advance(d["ends"], cap, f, d["paths"][0 if j == 0 else 1+(j-1)%3])
                self.assertLess(abs(gain - r**j), eps)
                total += gain
                self.assertLess(total, 3)
                self.assertLess(abs(total - (2+r-(1+r)*r**j)), eps)
                idx = [0, 2, 1][j % 3]
                for k, val in enumerate([r**j, r**(j+1), 0]):
                    i = (idx + k) % 3
                    self.assertLess(abs(cap[i] - f[i] - val), eps)

    def test_fifo_labelling(self):
        cases = self.db["flows"]["labelling"]
        for key, best, rounds in [("start", 8, 2), ("wide", 10, 1), ("small", 5, 2), ("cargo", 39, 10)]:
            data = cases[key]
            n, ends, cap = (data[k] for k in ("n", "ends", "c"))
            self.assertEqual(len(data["passes"]), rounds + 1)
            f = data["passes"][0]["f"].copy()
            if key in ("small", "cargo"):
                self.assertFalse(any(f))
            for j, row in enumerate(data["passes"]):
                self.assertEqual(row["f"], f)
                balance = [0] * n
                residual = [[] for _ in range(n)]
                for i, (u, v) in enumerate(ends):
                    self.assertTrue(0 <= f[i] <= cap[i])
                    balance[u] += f[i]
                    balance[v] -= f[i]
                    if f[i] < cap[i]:
                        residual[u].append((v, i, 0, cap[i] - f[i]))
                    if f[i]:
                        residual[v].append((u, i, 1, f[i]))
                self.assertFalse(any(balance[1:-1]))
                tags, seen, todo = [[]] + [None] * (n - 1), [], [0]
                for k, frame in enumerate(row["frames"]):
                    self.assertEqual(frame, dict(tags=tags, seen=seen, todo=todo))
                    if tags[-1] or not todo:
                        self.assertEqual(k + 1, len(row["frames"]))
                        break
                    u = todo.pop(0)
                    seen.append(u)
                    for v, i, back, room in residual[u]:
                        if tags[v] is None:
                            tags[v] = [u, i, back, min(tags[u][3], room) if u else room]
                            todo.append(v)
                else:
                    self.fail(key)
                if not todo:
                    self.assertEqual(j, rounds)
                    self.assertIsNone(tags[-1])
                    self.assertEqual(row["path"], [])
                    self.assertEqual(row["gain"], 0)
                    self.assertEqual(balance[0], best)
                    self.assertEqual(sum(cap[i] for i, (u, v) in enumerate(ends)
                                         if u in seen and v not in seen), best)
                else:
                    v, path, gain = n - 1, [], tags[-1][3]
                    self.assertGreater(gain, 0)
                    while v:
                        v, i, back, _ = tags[v]
                        path.insert(0, [i, back])
                        f[i] += gain * (1 - 2 * back)
                    self.assertEqual(row["path"], path)
                    self.assertEqual(row["gain"], gain)
        table = cases["table"]
        full = cases["start"]["passes"][0]["frames"][-1]
        self.assertEqual(table["todo"], [5, 6, 7])
        self.assertEqual(full["todo"], [5, 6, 2, 7])
        self.assertEqual(full["tags"][2], [4, 5, 1, 1])
        self.assertEqual(table["tags"], full["tags"][:2] + [None] + full["tags"][3:])
        self.assertEqual(cases["wide"]["passes"][0]["f"], cases["start"]["passes"][-1]["f"])
        self.assertEqual(cases["cargo"]["passes"][-1]["f"][20:], [23, 16, 6, 19, 14])

    def test_max_flow_and_cuts(self):
        for name, best, count, source_side in [("book", 8, 56, [0, 1]), ("exercise", 2, 16, [0, 1, 3])]:
            d = self.db["flows"][name]
            n, ends, f, c = (d[k] for k in ("n", "ends", "f", "c"))
            net = [0] * n
            self.assertEqual(len(f), len(ends))
            self.assertEqual(len(c), len(ends))
            for i, (u, v) in enumerate(ends):
                self.assertTrue(0 <= f[i] <= c[i])
                self.assertEqual(d["remaining"][i], [c[i]-f[i], f[i]])
                net[u] += f[i]
                net[v] -= f[i]
            self.assertEqual(net, [best] + [0]*(n-2) + [-best])
            cuts = d["cuts"]
            self.assertEqual(len(cuts), 2**(n-2))
            self.assertEqual(len({tuple(x["side"]) for x in cuts}), len(cuts))
            self.assertEqual(len({tuple(x["arcs"]) for x in cuts}), count)
            self.assertEqual([x["side"] for x in cuts if x["cap"] == best], [source_side])
            for row in cuts:
                s = row["side"]
                self.assertIn(0, s)
                self.assertNotIn(n-1, s)
                self.assertEqual(sorted(set(s)), s)
                self.assertEqual(row["arcs"], [i for i, (u, v) in enumerate(ends) if u in s and v not in s])
                self.assertEqual(row["cap"], sum(c[i] for i in row["arcs"]))
                incoming = sum(f[i] for i, (u, v) in enumerate(ends) if u not in s and v in s)
                self.assertEqual(sum(f[i] for i in row["arcs"])-incoming, best)
                self.assertGreaterEqual(row["cap"], best)

    def test_edge_packing(self):
        d = self.db["flows"]["unit"]
        paths = self.db["flows"]["packing"]
        self.assertEqual([len(p) for p in paths], [3, 3, 4])
        self.assertEqual(d["c"], [1] * 15)
        self.assertEqual(sorted(i for p in paths for i in p), [i for i, f in enumerate(d["f"]) if f])
        for edges in paths:
            vertices = [0]
            for i in edges:
                a, b = d["ends"][i]
                self.assertEqual(a, vertices[-1])
                vertices.append(b)
            self.assertEqual(vertices[-1], 7)
            self.assertEqual(len(set(vertices)), len(vertices))
        self.assertEqual(len({tuple(r["side"]) for r in d["cuts"]}), 64)
        self.assertEqual(len({tuple(r["arcs"]) for r in d["cuts"]}), 64)
        for row in d["cuts"]:
            S = row["side"]
            self.assertIn(0, S)
            self.assertNotIn(7, S)
            self.assertEqual(row["arcs"], [i for i, (a, b) in enumerate(d["ends"]) if a in S and b not in S])
            self.assertEqual(row["cap"], len(row["arcs"]))
            for path in paths:
                self.assertTrue(set(row["arcs"]).intersection(path))
        opt = [row["side"] for row in d["cuts"] if row["cap"] == 3]
        self.assertEqual(len(opt), 10)
        self.assertIn([0, 1, 2, 3], opt)

    def test_fans(self):
        data = self.db["flows"]["fans"]
        for key, sizes in [("four", [4, 2, 3, 4]), ("six", [2, 1, 2, 2, 1, 3])]:
            arms = data[key]
            self.assertEqual([len(arm) - 1 for arm in arms], sizes)
            self.assertEqual([arm[-1] for arm in arms], list(range(1, len(arms)+1)))
            self.assertTrue(all(arm[0] == 0 for arm in arms))
            self.assertEqual(set(itertools.chain.from_iterable(arms)), set(range(1+sum(sizes))))
            for left, right in itertools.combinations(arms, 2):
                self.assertEqual(set(left) & set(right), {0})
        self.assertEqual([len(c)-1 for c in data["cycles"]], [8, 8, 9, 8, 9, 10])
        for i, cycle in enumerate(data["cycles"]):
            start, end = data["six"][i], data["six"][(i+1) % 6]
            self.assertEqual(cycle, start[::-1] + end[1:] + [(i+j) % 6 + 1 for j in range(2, 7)])
            self.assertEqual(len(set(cycle)), len(cycle)-1)

    def test_cube_paths(self):
        tables = self.db["flows"]["cube"]
        self.assertEqual(len(tables), 5)
        for n, table in enumerate(tables, 1):
            self.assertEqual(len(table), 2**n)
            for x, row in enumerate(table):
                self.assertEqual(len(row), 2**n)
                for y, paths in enumerate(row):
                    self.assertEqual(len(paths), n)
                    if x == y:
                        self.assertEqual(paths, [[]] * n)
                        continue
                    d = bin(x ^ y).count("1")
                    inside = set()
                    for i, path in enumerate(paths):
                        bit = 1 << (n - 1 - i)
                        self.assertEqual((path[0], path[-1]), (x, y))
                        self.assertEqual(path[1], x ^ bit)
                        self.assertEqual(len(path) - 1, d if (x ^ y) & bit else d + 2)
                        self.assertEqual(len(set(path)), len(path))
                        self.assertTrue(inside.isdisjoint(path[1:-1]))
                        inside.update(path[1:-1])
                        for a, b in zip(path, path[1:]):
                            self.assertTrue(0 <= b < 2**n)
                            self.assertEqual(bin(a ^ b).count("1"), 1)

    def test_connectivity_parameters(self):
        data = self.db["flows"]
        rows = data["parameters"]
        expected = {(n, d, k, l) for n in range(1, 13) for d in range(n)
                    for k in range(d+1) for l in range(k, d+1)
                    if (k or not l) and (d < n // 2 or l == d)
                    and k >= min(d, 2*d+2-n)}
        self.assertEqual({tuple(r["values"]) for r in rows}, expected)
        self.assertEqual(len(rows), len(expected))
        self.assertEqual(data["figure412"], [[0, 5], [0, 6], [1, 6]])
        for row in rows + [{"values": [10, 4, 2, 3], "links": data["figure412"]}]:
            n, d, k, l = row["values"]
            adj = [0] * n
            for a, b in (list(itertools.combinations(range(d+1), 2))
                         + list(itertools.combinations(range(d+1, n), 2)) + row["links"]):
                self.assertTrue(0 <= a < b < n)
                self.assertFalse(adj[a] & (1 << b))
                adj[a] |= 1 << b
                adj[b] |= 1 << a
            low = min(ns.bit_count() for ns in adj)
            vertex, edge = n-1, n-1
            full = (1 << n)-1
            for side in range(1, full+1):
                if side != full and side & 1:
                    edge = min(edge, sum((adj[i] & (full ^ side)).bit_count()
                                         for i in range(n) if side >> i & 1))
                if n - side.bit_count() < vertex:
                    seen = side & -side
                    todo = seen
                    while todo:
                        u = todo & -todo
                        new = adj[u.bit_length()-1] & side & ~seen
                        seen |= new
                        todo = (todo ^ u) | new
                    if seen != side:
                        vertex = n - side.bit_count()
            self.assertEqual((low, vertex, edge), (d, k, l), row)

    def test_shortest_deletion(self):
        graph = self.db["flows"]["shortcut"]
        edges = graph["ends"]
        shortest, top, bottom = graph["paths"]
        self.assertEqual([len(shortest), len(top), len(bottom)], [3, 4, 4])
        self.assertFalse(set(top) & set(bottom))
        self.assertEqual(len(edges), len({tuple(pair) for pair in edges}))
        def paths(x, seen):
            if x == 7:
                yield []
            for i, (a, b) in enumerate(edges):
                if a == x and b not in seen:
                    for tail in paths(b, seen | {b}):
                        yield [i] + tail
        self.assertCountEqual(list(paths(0, {0})), graph["paths"])
        for gone, expected in [([], 2), (shortest, 0), (top, 1), (bottom, 1)]:
            cuts = []
            for bits in range(64):
                side = {0} | {v+1 for v in range(6) if bits & (1 << v)}
                cuts.append(sum(i not in gone and a in side and b not in side
                                for i, (a, b) in enumerate(edges)))
            self.assertEqual(min(cuts), expected)

    def test_split_paths_and_separators(self):
        flows = self.db["flows"]
        d = flows["split"]
        for name, dest, f, r, number, k, minima in (
                ("directed", 7, flows["unit"]["ends"], "two", 30, 2, 2),
                ("undirected", 7, flows["unit"]["ends"], "three", 22, 3, 5),
                ("cuts", 5, d["between"], "paths", 8, 2, 3)):
            self.assertEqual(len(d[name]), number)
            self.assertEqual(len(d[r]), k)
            self.assertEqual(sum(len(x) == k for x in d[name]), minima)
            seen = set()
            for path in d[r]:
                v = 0
                for e in path:
                    a, b = f[e]
                    if name == "undirected" and b == v:
                        a, b = b, a
                    self.assertEqual(a, v)
                    self.assertNotIn(b, seen)
                    v = b
                    if v != dest:
                        seen.add(v)
                self.assertEqual(v, dest)
            for bits in range(1 << (dest - 1)):
                removed = [i for i in range(1, dest) if bits & (1 << (i-1))]
                reached = {0}
                oriented = f + ([[b, a] for a, b in f] if name == "undirected" else [])
                for _ in range(dest):
                    reached |= {b for a, b in oriented if a in reached and b not in removed}
                self.assertEqual(removed in d[name], dest not in reached)
        for key, base, S in [("one", "vertex", [0]), ("all", "between", [1, 2, 3, 4])]:
            self.assertEqual(d[key], [[i + 6 if i in S else i, j] for i, j in d[base]]
                             + [[i, i+6] for i in S])

    def test_dmp_traces(self):
        examples = self.db["dmp"]
        cases = {"board": (10, 0), "obstruction": (4, 4), "left": (6, 0), "right": (7, 0),
                 "five": (4, 1), "three": (2, 1), "pet": (1, 7), "theta": (1, 1)}

        def edge(pair):
            return tuple(sorted(pair))

        def rim(ring):
            return {edge(pair) for pair in zip(ring, ring[1:]+ring[:1])}

        def orient(p, q, r):
            return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

        def inside(point, poly):
            hits = 0
            for p, q in zip(poly, poly[1:]+poly[:1]):
                if (p[1] > point[1]) != (q[1] > point[1]):
                    hits += (orient(p, q, point) > 0) == (p[1] < q[1])
            return hits % 2 == 1

        for name, (length, unseen) in cases.items():
            g = examples[name]
            points, edges = g["points"], set(map(edge, g["edges"]))
            self.assertEqual((len(g["history"]), len(g["moves"])), (length+1, length))
            drawn = rim(g["ring"])
            for step, state in enumerate(g["history"]):
                faces, branches = state["faces"], state["branches"]
                self.assertEqual(len(faces), step+2)
                self.assertTrue(all(len(f) == len(set(f)) >= 3 for f in faces))
                self.assertEqual(sorted(e for f in faces for e in rim(f)), sorted(list(drawn)*2))
                shown = set().union(*map(set, faces))
                polygons = [[points[i] for i in f] for f in faces]
                areas = [sum(orient([0, 0], p, q) for p, q in zip(ps, ps[1:]+ps[:1])) for ps in polygons]
                self.assertTrue(all(areas))
                self.assertEqual(sum(a > 0 for a in areas), 1)
                for (i, j), (k, l) in itertools.combinations(drawn, 2):
                    a, b, c, d = (points[v] for v in (i, j, k, l))
                    self.assertFalse(orient(a, b, c)*orient(a, b, d) < 0 and
                                     orient(c, d, a)*orient(c, d, b) < 0)
                left = edges-drawn
                self.assertEqual(sorted(left), sorted(map(tuple, state["left"])))
                self.assertEqual(sorted(left), sorted(tuple(e) for b in branches for e in b["edges"]))
                for b in branches:
                    part = {tuple(e) for e in b["edges"]}
                    reached = {next(iter(part))}
                    while True:
                        interior = set().union(*map(set, reached))-shown
                        bigger = {e for e in left if interior.intersection(e)} | reached
                        if reached == bigger:
                            break
                        reached = bigger
                    self.assertEqual(reached, part)
                    pins = set().union(*map(set, part)) & shown
                    self.assertEqual(sorted(pins), sorted(b["pins"]))
                    self.assertEqual([j for j, f in enumerate(faces) if pins <= set(f)], b["places"])
                if step == length:
                    self.assertEqual(len(left), unseen)
                    if unseen and name != "theta":
                        self.assertTrue(any(not b["places"] for b in branches))
                    continue
                path, index = g["moves"][step]
                self.assertEqual(len(path), len(set(path)))
                self.assertFalse(shown.intersection(path[1:-1]))
                ear = {edge(e) for e in zip(path, path[1:])}
                b, = [b for b in branches if ear <= set(map(tuple, b["edges"]))]
                self.assertTrue({path[0], path[-1]} <= set(b["pins"]))
                self.assertIn(index, b["places"])
                self.assertTrue(all(u["places"] for u in branches))
                if any(len(u["places"]) == 1 for u in branches):
                    self.assertEqual(len(b["places"]), 1)
                for a, c in ear:
                    mid = [(x+y)/2 for x, y in zip(points[a], points[c])]
                    self.assertEqual(inside(mid, polygons[index]), areas[index] < 0)
                drawn |= ear
        self.assertEqual(examples["theta"]["history"][-1]["branches"][0]["places"], [0, 1, 2])

    def test_boundary_separation(self):
        data = self.db["dmp"]["transfer"]
        z, w, y, u, x = data["points"]
        self.assertEqual(data["edges"][-1], [4, 2])
        self.assertEqual((z, w, y), ([0, 6], [0, -6], [5, 0]))
        self.assertLess(6*u[0]+5*abs(u[1]), 30)
        self.assertGreater(6*x[0]+5*abs(x[1]), 30)

    def test_regular_solids(self):
        shapes = [("tetrahedron", 4, 6, 4, 3, 3), ("cube", 8, 12, 6, 4, 3),
                  ("regularOctahedron", 6, 12, 8, 3, 4), ("dodecahedron", 20, 30, 12, 5, 3),
                  ("icosahedron", 12, 30, 20, 3, 5)]
        phi = (1 + 5 ** .5) / 2
        for name, v, e, f, h, k in shapes:
            g = self.db["grids"][name]
            coords = [[a+b*phi for a, b in row] for row in g["xyz"]]
            self.assertEqual((len(coords), len(g["edges"]), len(g["rims"])), (v, e, f))
            self.assertEqual(len(g["points"]), v)
            self.assertEqual([sum(i in t for t in g["edges"]) for i in range(v)], [k]*v)
            distances = {(i, j): round(sum((x-y)**2 for x, y in zip(coords[i], coords[j])), 8)
                         for i, j in itertools.combinations(range(v), 2)}
            shortest = min(distances.values())
            self.assertGreater(shortest, 0)
            self.assertEqual({tuple(sorted(t)) for t in g["edges"]},
                             {p for p, d in distances.items() if d == shortest})
            for rim in g["rims"]:
                corner = {t[1] for t in rim}
                self.assertEqual(len(corner), h)
                normal = [sum(coords[i][j] for i in corner) for j in range(3)]
                heights = [round(sum(x*y for x, y in zip(pt, normal)), 8) for pt in coords]
                self.assertEqual({i for i in range(v) if heights[i] == max(heights)}, corner)
            if name == "tetrahedron":
                stretched = [(x, y, 2*z) for x, y, z in coords]
                self.assertEqual({sum((x-y)**2 for x, y in zip(stretched[i], stretched[j]))
                                  for i, j in g["edges"]}, {8, 20})

    def test_pentagon_permutations(self):
        perms = self.db["duals"]["permutations"]
        self.assertEqual(len(perms), 120)
        self.assertEqual({tuple(p) for p, _ in perms}, set(itertools.permutations(range(5))))
        dihedral = {tuple((a + k*i) % 5 for i in range(5)) for a in range(5) for k in [-1, 1]}
        self.assertEqual({tuple(p) for p, failed in perms if not failed}, dihedral)
        for p, failed in perms:
            self.assertEqual(failed, [i for i in range(5) if (p[(i+1) % 5] - p[i]) % 5 in (2, 3)])
            for i in failed:
                j = (i+1) % 5
                u, v = p[i], p[j]
                def arc(a, b):
                    return {5 + (a+d) % 5 for d in range(1, (b-a) % 5)}
                left = [{i,j}, arc(u,v), arc(v,u)]
                right = [{5+u}, {5+v}, set(range(5)) - {i,j}]
                self.assertEqual(set.union(*(left+right)), set(range(10)))
                self.assertEqual(sum(map(len, left+right)), 10)
                edges = [(k+x, k+(x+1) % 5) for k in (0,5) for x in range(5)]
                edges.extend((x, 5+p[x]) for x in range(5))
                for group in left + right:
                    self.assertEqual(sum(x in group and y in group for x, y in edges), len(group)-1)
                for l, r in itertools.product(left, right):
                    self.assertTrue(any(x in l and y in r or x in r and y in l for x, y in edges))

    def test_k5_split(self):
        divisions = set()
        for row in self.db["duals"]["split"]:
            edges = {frozenset(e) for e in row["edges"]}
            left, right = row["left"], row["right"]
            self.assertEqual(len(edges), 11)
            self.assertEqual(left[0], 0)
            self.assertEqual(right[0], 1)
            self.assertEqual(sorted(left + right), list(range(6)))
            self.assertTrue(all(frozenset((x, y)) in edges for x in left for y in right))
            merged = {frozenset(max(0, v-1) for v in e) for e in edges if e != {0, 1}}
            self.assertEqual(merged, {frozenset(p) for p in itertools.combinations(range(5), 2)})
            divisions.add(frozenset((frozenset(left[1:]), frozenset(right[1:]))))
        self.assertEqual(len(divisions), 3)

    def test_dual_edges(self):
        d = self.db["duals"]
        for left, right, degrees in (
            (d["fig322"], d["dual322"], [6, 3, 4, 3, 2]),
            (d["left"]["edges"], d["leftDual"], [3, 3, 3, 3, 5, 3]),
            (d["right"]["edges"], d["rightDual"], [3, 3, 3, 3, 4, 4]),
            (d["prism"]["edges"], d["bonds"]["edges"], [4, 3, 4, 3, 4]),
        ):
            self.assertEqual(len(left), len(right))
            self.assertEqual([sum(e.count(i) for e in right) for i in range(len(degrees))], degrees)
            evens = set()
            for bits in itertools.product((False, True), repeat=len(left)):
                odd = set()
                for use, (x, y) in zip(bits, left):
                    if use:
                        odd ^= {x}
                        odd ^= {y}
                if not odd:
                    evens.add(frozenset(i for i, b in enumerate(bits) if b))
            cuts = {frozenset(i for i, (x, y) in enumerate(right) if bits[x] != bits[y])
                    for bits in itertools.product((False, True), repeat=len(degrees))}
            self.assertEqual(evens, cuts)
        self.assertEqual(d["dual322"][7], [0, 0])
        self.assertEqual(d["left"]["edges"], d["right"]["edges"])
        minimal = {b for b in cuts if b and not any(a and a < b for a in cuts)}
        self.assertEqual(len(d["cycles"]), len(minimal))
        self.assertEqual(len(minimal), 14)
        for index, row in enumerate(d["cycles"]):
            u = row["start"]
            edges, seen = set(), set()
            for e, v in row["steps"]:
                self.assertNotIn(u, seen)
                self.assertNotIn(e, edges)
                self.assertEqual({u, v}, set(left[e]))
                seen.add(u)
                edges.add(e)
                u = v
            self.assertEqual(u, row["start"])
            if index == 4:
                self.assertEqual(edges, {2, 4, 5, 7})
            s = row["shore"]
            self.assertEqual(edges, {i for i, (x, y) in enumerate(right) if (x in s) != (y in s)})
            minimal.remove(frozenset(edges))
        self.assertFalse(minimal)

    def test_fundamental_cycles(self):
        d = self.db["branches"]
        for b in d["bases"]:
            for j, cycle in enumerate(b["cycles"]):
                if j in b["tree"]:
                    self.assertFalse(cycle)
                    continue
                self.assertEqual(set(cycle) - set(b["tree"]), {j})
                ends = [v for i in cycle for v in d["k4"][i]]
                self.assertTrue(all(ends.count(v) == 2 for v in set(ends)))
            self.assertEqual(b["times"], [sum(i in c for c in b["cycles"]) for i in range(6)])
        self.assertEqual([b["times"][3] for b in d["bases"]], [3, 1])

    def test_outer_pair(self):
        d = self.db["branches"]
        all_edges = [tuple(sorted(e)) for g in d["six"] for e in g]
        self.assertEqual(sorted(all_edges), list(itertools.combinations(range(6), 2)))
        for pt in d["sixPoints"]:
            self.assertEqual(len(set(map(tuple, pt))), 6)

    def test_outer_boundaries(self):
        d = self.db["branches"]
        self.assertEqual(d["diamondBounds"], [[0, 1, 2, 3], [0, 3, 4]])
        for coords, ids in zip(d["diamondPoints"], d["diamondBounds"], strict=True):
            boundary = []
            for i, (u, v) in enumerate(d["diamond"]):
                x, y = coords[u]
                a, b = coords[v]
                signs = [(a-x)*(t-y)-(b-y)*(s-x) for j, (s, t) in enumerate(coords)
                         if j not in (u, v)]
                self.assertNotIn(0, signs)
                if min(signs) > 0 or max(signs) < 0:
                    boundary.append(i)
            self.assertEqual(boundary, ids)

    def test_branch_contacts_and_minor(self):
        d = self.db["branches"]
        self.assertEqual(d["edges"][:9], [[i, (i+1) % 9] for i in range(9)])
        self.assertEqual(d["labels"], [0]*9+[1]*5+[2]*7+[3]*4+[4])
        self.assertEqual(d["pins"], [[0, 1, 2], [0, 1, 2], [3, 5, 6, 8], [4, 7]])
        out = {}
        for i, pins in enumerate(d["pins"], 1):
            nodes = {x for e, k in zip(d["edges"], d["labels"]) if k == i for x in e}
            self.assertEqual(sorted(nodes & set(range(9))), pins)
            for x in nodes - set(pins):
                self.assertEqual(out.setdefault(x, i), i)
        self.assertEqual(sorted(out), list(range(9,17)))
        self.assertEqual(d["original"][:5], d["retained"])
        a, b = d["retained"][0]
        self.assertEqual((a, b), (1, 2))
        self.assertEqual([[a if x == b else x for x in e] for e in d["retained"][1:]],
                         [[d["pick"][x] for x in e] for e in d["star"]])
        self.assertEqual({x for e in d["retained"] for x in e}, set(range(7)) - {4})

    def test_subdivision_routes(self):
        r = self.db["subdivision"]
        self.assertEqual(len(r), 9)
        self.assertEqual(sorted(map(len, r)), [2]*5+[3]*4)
        self.assertEqual([(p[0], p[-1]) for p in r], list(itertools.product((0, 8, 7), (5, 4, 1))))
        self.assertEqual(sorted(v for p in r for v in p[1:-1]), [2, 3, 6, 9])
        edges = [sorted(pair) for p in r for pair in zip(p, p[1:])]
        for view in self.db["views"]:
            actual = [sorted([view["nodes"][i], view["nodes"][j]]) for i, j in view["edges"]]
            self.assertEqual(sorted(edges+[[2, 3], [6, 9]]), sorted(actual))

    def test_figure36_contractions(self):
        data = self.db["grids"]
        source = data["fig34"]
        adj = [{v for edge in source["edges"] if u in edge for v in edge if v != u}
               for u in range(5)]
        self.assertEqual([t for t, _ in source["contractions"]], sorted(adj[3]))
        for t, (common, f) in source["contractions"]:
            self.assertEqual(common, sorted(adj[3] & adj[t]))
            self.assertEqual(f[t], f[3])
            self.assertEqual(sorted(set(f)), list(range(4)))
            projected = {tuple(sorted((f[u], f[v]))) for u, v in source["edges"] if f[u] != f[v]}
            self.assertEqual(len(projected), 9 - 1 - len(common))
            expected = data["fig36five" if t in (0, 1) else "fig36six"]
            self.assertEqual(sorted(projected), list(map(tuple, expected["edges"])))
            self.assertEqual(expected["points"], [source["points"][v] for v in (0, 1, 2, 4)])

    def test_straight_drawings(self):
        data = self.db["grids"]
        self.assertEqual((len(data["left"]["edges"]), len(data["right"]["edges"])), (15, 21))
        for name, grid in data.items():
            pts, edges = grid["points"], grid["edges"]
            self.assertEqual(len(pts), len(set(map(tuple, pts))), name)
            self.assertEqual(len(edges), len({tuple(sorted(e)) for e in edges}), name)
            if grid["source"]:
                self.assertEqual(len(pts), len(grid["source"]))

            def orient(edge, v):
                (a, b), (c, d) = (pts[i] for i in edge)
                x, y = pts[v]
                return (c - a) * (y - b) - (d - b) * (x - a)

            for e in edges:
                self.assertNotEqual(*e)
                self.assertTrue(all(orient(e, v) for v in range(len(pts)) if v not in e), name)
            hits = []
            for (i, e), (j, f) in itertools.combinations(enumerate(edges), 2):
                if (orient(e, f[0]) * orient(e, f[1]) < 0 and
                        orient(f, e[0]) * orient(f, e[1]) < 0):
                    hits.append([i, j])
            self.assertEqual(hits, sorted(grid.get("hits", [])), name)
        self.assertEqual(sorted(tuple(sorted(e)) for k in ("primal", "otherLayer")
                                for e in data[k]["edges"]), list(itertools.combinations(range(8), 2)))

    def test_thickness_and_crossings(self):
        data = self.db["grids"]
        for n in (8, 9, 10):
            edges = [tuple(e) for k in ("first10", "second10", "fan")
                     for e in data[k]["edges"] if max(e) < n]
            self.assertEqual(sorted(edges), list(itertools.combinations(range(n), 2)))
        for key, sizes, count in [("k5", [1]*5, 1), ("k6", [1]*6, 3), ("k33", [3, 3], 1),
                                  ("k44", [4, 4], 4), ("k223", [2, 2, 3], 2)]:
            group = [i for i, k in enumerate(sizes) for _ in range(k)]
            self.assertEqual(data[key]["edges"], [
                [x, y] for x, y in itertools.combinations(range(sum(sizes)), 2)
                if group[x] != group[y]])
            self.assertEqual(len(data[key]["hits"]), count)

    def test_peripheral_cycles(self):
        drawings = self.db["grids"]
        for key, counts in [("grinberg", {5: 21, 8: 3, 9: 1}), ("tutte", {4: 6, 5: 15, 9: 1, 10: 3}),
                            ("fragment", {4: 2, 5: 5, 9: 1}), ("augmented", {3: 1, 4: 2, 5: 5, 8: 1}),
                            ("prism", {4: 5, 5: 11, 7: 2, 8: 2, 9: 1}), ("tetrahedron", {3: 4}),
                            ("cube", {4: 6}), ("regularOctahedron", {3: 8}), ("dodecahedron", {5: 12}),
                            ("icosahedron", {3: 20})]:
            grid = drawings[key]
            edges, pts, rims = grid["edges"], grid["points"], grid["rims"]
            self.assertEqual(len(pts) + len(rims), 2 + len(edges))
            self.assertEqual(sorted(map(len, rims)), sorted(d for d in counts for _ in range(counts[d])))
            uses = [0] * len(edges)
            areas = []
            for route in rims:
                self.assertEqual(len(route), len({v for _, v in route}))
                prev = route[-1][1]
                area = 0
                for e, v in route:
                    self.assertEqual(sorted(edges[e]), sorted([prev, v]))
                    uses[e] += 1
                    x, y = pts[prev]
                    a, b = pts[v]
                    area += x * b - y * a
                    prev = v
                self.assertNotEqual(area, 0)
                areas.append(abs(area))
            self.assertTrue(all(k == 2 for k in uses))
            self.assertEqual(2 * max(areas), sum(areas))
            self.assertEqual(areas.count(max(areas)), 1)
        self.assertEqual(drawings["fragment"]["edges"] + [[4, 6]], drawings["augmented"]["edges"])
        for key, k in [("prism", 2), ("tutte", 3)]:
            self.assertEqual(drawings[key]["edges"][:21*k],
                             [[a+15*i, b+15*i] for i in range(k) for a, b in drawings["fragment"]["edges"]])

    def test_face_walks(self):
        data = self.db["faces"]
        self.assertEqual(len(data["ends"]), 12)
        self.assertEqual(data["degrees"], [9, 1, 6, 3, 2, 3])
        self.assertEqual([len(w) for w in data["walks"]], [2, 1, 2, 1, 1, 1])
        incident = [[] for _ in data["ends"]]
        for face, walks in enumerate(data["walks"]):
            self.assertEqual(sum(len(steps) for _, steps in walks), data["degrees"][face])
            for start, steps in walks:
                here = start
                for edge, end in steps:
                    self.assertEqual(sorted(data["ends"][edge]), sorted([here, end]))
                    incident[edge].append(face)
                    here = end
                self.assertEqual(here, start)
        self.assertEqual(incident, data["sides"])
        self.assertEqual([i + 1 for i, (a, b) in enumerate(incident) if a == b], [8, 11, 12])

    def test_circuit_equations(self):
        data = self.db["circuit"]
        self.assertEqual(data["edges"], [[0, 1], [2, 1], [3, 0], [3, 1], [2, 3]])
        self.assertEqual(data["M"], [[(a == i) - (b == i) for a, b in data["edges"]]
                                     for i in range(4)])

        def dot(a, b):
            return sum(x * y for x, y in zip(a, b))

        def expand(A, values):
            return tuple(dot(col, values) for col in zip(*A))

        for key, tree in (("book", [2, 3, 4]), ("exercise", [0, 1, 3])):
            d = data[key]
            self.assertEqual(d["tree"], tree)
            self.assertEqual(d["extra"], sorted(set(range(5)) - set(tree)))
            for A, pivots in ((d["B"], tree), (d["C"], d["extra"])):
                self.assertEqual(len(A), len(pivots))
                for i, row in enumerate(A):
                    self.assertEqual(len(row), 5)
                    self.assertEqual([row[j] for j in pivots], [int(j == i) for j in range(len(A))])
            for b in d["B"] + data["M"]:
                for c in d["C"]:
                    self.assertEqual(dot(b, c), 0)
            for w1, w2, u3, u4, u5 in itertools.product(range(-2, 3), repeat=5):
                w = (w1, w2, w1, -w1 - w2, -w2)
                u = (u4 - u3, u4 + u5, u3, u4, u5)
                self.assertEqual(expand(d["C"], [w[j] for j in d["extra"]]), w)
                self.assertEqual(expand(d["B"], [u[j] for j in tree]), u)
                self.assertEqual(dot(u, w), 0)

    def test_shortest_paths(self):
        paths = self.db["paths"]
        for key, n, roots in [("tree", 7, 1), ("example", 6, 1), ("matrix", 6, 6),
                              ("grid", 11, 1), ("fares", 6, 6)]:
            d = paths[key]
            edges, costs = d["edges"], d["costs"]
            self.assertEqual(len(edges), len(costs))
            self.assertEqual(len(d["runs"]), roots)
            self.assertTrue(all(w > 0 for w in costs))
            distances = [[0 if i == j else float("inf") for j in range(n)] for i in range(n)]
            for (u, v), w in zip(edges, costs):
                self.assertEqual(distances[u][v], float("inf"))
                distances[u][v] = w
            for k, u, v in itertools.product(range(n), repeat=3):
                distances[u][v] = min(distances[u][v], distances[u][k] + distances[k][v])
            for r, run in enumerate(d["runs"]):
                self.assertEqual(len(run["steps"]), n - 1)
                self.assertEqual(len(run["labels"]), n)
                self.assertEqual(run["labels"][-1], distances[r])
                labels, seen = [None]*n, {r}
                labels[r] = 0
                self.assertEqual(run["labels"][0], labels)
                for j, selected in enumerate(run["steps"], 1):
                    candidates = []
                    for i, (u, v) in enumerate(edges):
                        if u in seen and v not in seen:
                            val = labels[u] + costs[i]
                            candidates.append((val, i))
                            if labels[v] is None or val < labels[v]:
                                labels[v] = val
                    self.assertEqual(min(candidates)[1], selected)
                    self.assertEqual(run["labels"][j], labels)
                    seen.add(edges[selected][1])
        self.assertEqual(paths["matrix"]["runs"][1]["labels"][-1][4], 5)
        self.assertEqual(paths["fares"]["runs"][0]["labels"][-1][1], 35)
        self.assertEqual(sum(self.db["mst"]["book"]["cost"][e] for e in paths["minimum"]), 13)
        self.assertEqual(paths["tree"]["runs"][0]["labels"][-1][5], 8)
        grid = paths["grid"]
        for key, total in [("incoming", 40), ("toward", 47)]:
            tree = paths[key]
            self.assertEqual(sum(grid["costs"][e] for e in tree), total)
            targets = dict(grid["edges"][e] for e in tree)
            self.assertEqual(set(targets), set(range(11)) - {1})
            for start in range(11):
                for _ in range(10):
                    start = targets.get(start, start)
                self.assertEqual(start, 1)

    def test_all_pours(self):
        for d, count, minimum in zip(self.db["puzzles"]["water"], [26,25,16,17], [8,0,7,0]):
            caps = d["caps"]
            states = {tuple(r["levels"]):r for r in d["states"]}
            self.assertEqual(len(d["states"]), count)
            start = (caps[0],0,0)
            todo, dist = [start], {start:0}
            for x in todo:
                actual = []
                for i, j in itertools.permutations(range(3), 2):
                    amount = min(x[i], caps[j]-x[j])
                    if not amount:
                        continue
                    dest = list(x)
                    dest[i] -= amount
                    dest[j] += amount
                    actual.append(dest)
                    if tuple(dest) not in dist:
                        dist[tuple(dest)] = dist[x]+1
                        todo.append(tuple(dest))
                self.assertEqual(states[x]["distance"], dist[x])
                self.assertEqual(states[x]["next"], actual)
            self.assertEqual(set(dist), set(states))
            best = min((dist[x] for x in dist if x.count(caps[0]//2)==2), default=0)
            self.assertEqual(minimum, best)
            self.assertEqual(len(d["solution"]), best)
            x = start
            for y in d["solution"]:
                self.assertIn(y, states[x]["next"])
                x = tuple(y)
            if best:
                self.assertEqual(x.count(caps[0]//2), 2)

    def test_river_crossing(self):
        plans = [[(False,)*4]]
        for _ in range(7):
            new = []
            for path in plans:
                s = path[-1]
                self.assertNotEqual(s, (True,)*4)
                for rider in range(4):
                    if s[rider] == s[0]:
                        t = tuple(not v if i in (0,rider) else v for i,v in enumerate(s))
                        if t[0] == t[2] or (t[1] != t[2] and t[3] != t[2]):
                            new.append(path+[t])
            plans = new
        solutions = [[list(v) for v in path] for path in plans if all(path[-1])]
        self.assertEqual(len(solutions), 2)
        self.assertEqual(solutions, self.db["puzzles"]["river"])

    def test_minimum_tree_algorithms(self):
        for key, n, minimum in [("book", 7, 21), ("left", 7, 18), ("right", 6, 10)]:
            d = self.db["mst"][key]
            edges, costs = d["edges"], d["cost"]
            indices = range(len(edges))
            self.assertEqual(len(costs), len(edges))
            self.assertEqual(len(d["runs"]), 2)

            def components(es):
                group = list(range(n))
                for i in es:
                    a, b = (group[v] for v in edges[i])
                    group = [b if c == a else c for c in group]
                return group

            trees = [t for t in itertools.combinations(indices, n-1)
                     if len(set(components(t))) == 1]
            totals = {t: sum(costs[i] for i in t) for t in trees}
            self.assertEqual(min(totals.values()), minimum)
            if key == "book":
                self.assertEqual(list(totals.values()).count(minimum), 1)
            if key == "left":
                self.assertNotEqual(*[sorted(run["prim"][0]["steps"]) for run in d["runs"]])
            for order, run in enumerate(d["runs"]):
                ids = sorted(indices, reverse=bool(order))
                ids.sort(key=costs.__getitem__)
                kruskal = []
                for i in ids:
                    u, v = edges[i]
                    group = components(kruskal)
                    if group[u] != group[v]:
                        kruskal.append(i)
                self.assertEqual(kruskal, run["kruskal"])
                self.assertEqual(totals[tuple(sorted(kruskal))], minimum)
                self.assertEqual(len(run["prim"]), n)
                for root, trace in enumerate(run["prim"]):
                    seen, steps, labels = {root}, [], [None]*n
                    labels[root] = 0
                    self.assertEqual(len(trace["labels"]), n)
                    self.assertEqual(trace["labels"][0], labels)
                    for k in range(1, n):
                        crossing = [i for i in ids if len(seen.intersection(edges[i])) == 1]
                        for i in reversed(crossing):
                            v, = set(edges[i]) - seen
                            labels[v] = costs[i]
                        self.assertEqual(trace["labels"][k], labels)
                        steps.append(crossing[0])
                        seen.update(edges[steps[-1]])
                    self.assertEqual(steps, trace["steps"])
                    self.assertEqual(totals[tuple(sorted(steps))], minimum)
                    self.assertEqual(sum(labels), minimum)

    def test_spanning_tree_enumeration(self):
        for key, n, count in [("six", 6, 66), ("four", 4, 16)]:
            d = self.db["counts"][key]
            expected = set()
            for candidate in itertools.combinations(range(len(d["edges"])), n - 1):
                reached = {0}
                for _ in range(n - 1):
                    for i in candidate:
                        u, v = d["edges"][i]
                        if u in reached or v in reached:
                            reached.update((u, v))
                if len(reached) == n:
                    expected.add(candidate)
            self.assertEqual(count, len(d["trees"]))
            self.assertEqual(expected, {tuple(t) for t in d["trees"]})
            self.assertEqual(count, len(expected))

    def test_tournament_tree_types(self):
        d = self.db["counts"]["four"]
        edges = list(itertools.combinations(range(4), 2))
        self.assertEqual([tuple(e) for e in d["edges"]], edges)
        self.assertEqual(len(d["representatives"]), 8)
        self.assertEqual(len(d["rename"]), 16)
        self.assertEqual(len(d["group"]), 16)

        def transform(t, p=range(4)):
            return sorted((p[edges[k][0]], p[edges[k][1]]) for k in t)

        classes = {}
        for i, t in enumerate(d["trees"]):
            rename = d["rename"][i]
            self.assertEqual(sorted(rename), list(range(4)))
            group = d["group"][i]
            rep = d["representatives"][group]
            self.assertEqual(d["group"][rep], group)
            self.assertEqual(transform(t, rename), transform(d["trees"][rep]))
            canonical = tuple(min(transform(t, p) for p in itertools.permutations(range(4))))
            self.assertEqual(classes.setdefault(canonical, group), group)
        self.assertEqual(len(classes), 8)
        self.assertEqual(set(classes.values()), set(range(8)))

    def test_vector_bases(self):
        for key, vertices, tree, scale, g, f in [
            ("book", 6, range(5), 2, [18,15,7,8,10,1,9,14,4], [-4,4,3,1,3,0,1,-4,0]),
            ("exercise", 7, range(6,12), 1, [-1,2,-1,0,-1,2,4,2,-3,1,1,-2],
             [8,4,1,6,-5,4,4,-11,-7,-12,7,11]),
        ]:
            data = self.db["vectors"][key]
            edges = data["edges"]
            self.assertEqual(data["tree"], list(tree))
            self.assertEqual(data["extra"], sorted(set(range(len(g))) - set(tree)))
            self.assertEqual(data["cycleScale"], scale)
            self.assertEqual(len(edges), len(g))
            self.assertEqual(len(data["P"]), vertices - 1)
            self.assertEqual(len(data["B"]), vertices - 1)
            self.assertEqual(len(data["C"]), len(edges) - vertices + 1)
            for p, row in zip(data["P"], data["B"]):
                self.assertEqual(len(p), vertices)
                self.assertEqual(row, [p[x] - p[y] for x, y in edges])
            for row in data["C"]:
                self.assertEqual(len(row), len(edges))
                balance = [0] * vertices
                for (x, y), z in zip(edges, row):
                    balance[x] += z
                    balance[y] -= z
                self.assertEqual(balance, [0] * vertices)
                for b in data["B"]:
                    self.assertEqual(sum(x*y for x, y in zip(row, b)), 0)
            for table, pivots, kind, result in [("B", "tree", "cut", g), ("C", "extra", "cycle", f)]:
                rows = data[table]
                for i, row in enumerate(rows):
                    self.assertEqual([row[j] for j in data[pivots]],
                                     [int(i == k) for k in range(len(rows))])
                self.assertEqual(data[kind], [result[j] for j in data[pivots]])
                self.assertEqual(data[kind + "Result"], result)
                self.assertEqual([sum(x*y for x, y in zip(data[kind], col)) for col in zip(*rows)], result)

    def test_molecules(self):
        rows = self.db["alkanes"]
        self.assertEqual(len(rows), 5)
        for m, row, skeleton in zip([1, 2, 3, 4, 4], rows,
                                    [[0], [1,1], [1,1,2], [1,1,2,2], [1,1,1,3]]):
            self.assertEqual(len(row), 3*m + 1)
            carbon = [0] * m
            degree = [0] * (len(row)+1)
            for v, u in enumerate(row, 1):
                self.assertTrue(0 <= u < min(v, m))
                degree[v] += 1
                degree[u] += 1
                if v < m:
                    carbon[v] += 1
                    carbon[u] += 1
            self.assertEqual(degree, [4]*m + [1]*(2*m+2))
            self.assertEqual(sorted(carbon), skeleton)

    def test_tree_and_cotree(self):
        edges = self.db["figure25"]
        self.assertEqual([e["ends"] for e in edges], [[0,1],[0,3],[2,3],[3,4],
                         [2,5],[2,4],[4,5],[1,5],[1,2]])
        tree = {i for i,e in enumerate(edges) if e["tree"]}
        self.assertEqual(tree, {0,2,3,4,8})

        def reached(indices, start):
            seen = {start}
            for _ in range(5):
                for j in indices:
                    ends = set(edges[j]["ends"])
                    if seen & ends:
                        seen |= ends
            return seen

        self.assertEqual(reached(tree,0), set(range(6)))
        for i, edge in enumerate(edges):
            x, y = edge["ends"]
            if i in tree:
                side = reached(tree - {i}, x)
                self.assertNotIn(y, side)
                expected = {j for j,e in enumerate(edges) if len(side.intersection(e["ends"])) == 1}
            else:
                expected = {i} | {j for j in tree if y not in reached(tree - {j}, x)}
            self.assertEqual(edge["marked"], sorted(expected))

    def test_primitive_powers(self):
        data = self.db["powers"]
        def check(A, exponent):
            n = len(A)
            self.assertTrue(all(len(row) == n and set(row) <= {0, 1} for row in A))
            B = A
            seen = set()
            for k in range(1, (n - 1)**2 + 2):
                if all(map(all, B)):
                    self.assertEqual(k, exponent)
                    return
                support = tuple(x > 0 for row in B for x in row)
                if support in seen:
                    break
                seen.add(support)
                B = [[sum(a*b for a,b in zip(row,col)) for col in zip(*A)] for row in B]
            self.assertIsNone(exponent)

        def check_tournament(A, k):
            for i,row in enumerate(A):
                for j,x in enumerate(row):
                    self.assertEqual(x + A[j][i], int(i != j))
            check(A, k)

        check(data["pageA"], 3)
        check(data["pageB"], None)
        check(data["exerciseA"], None)
        self.assertEqual(data["exerciseB"], data["B"][2])
        check_tournament(data["exerciseB"], 9)
        for key, k in [("sixThree", 3), ("fiveFour", 4), ("sixFive", 5), ("fiveSix", 6)]:
            check_tournament(data[key], k)
        for name in ["A", "B"]:
            self.assertEqual(len(data[name]), 7)
            for n,A in enumerate(data[name], 2):
                self.assertEqual(len(A), n)
                check(A, (n-1)**2 + int(name == "A"))
        self.assertEqual(len(data["slow"]), 4)
        for n,A in enumerate(data["slow"], 5):
            self.assertEqual(len(A), n)
            check_tournament(A, n+2)

    def test_matrix_examples(self):
        diagrams = self.db["matrices"]
        four = [[0,1], [0,1], [2,1], [2,3], [3,0], [2,0], [3,3]]
        self.assertEqual(diagrams["four"]["edges"], four)
        self.assertEqual(diagrams["withoutLoop"]["edges"], four[:-1])
        self.assertEqual(diagrams["six"]["edges"],
                         [[0,1], [0,4], [4,3], [4,5], [3,2], [3,5], [5,2], [1,2], [1,3]])
        self.assertEqual(diagrams["diamond"]["edges"],
                         [[0,1], [0,2], [1,3], [2,3], [1,4], [2,5]])
        self.assertEqual(diagrams["triangles"]["edges"],
                         [[0,1], [0,2], [1,2], [1,3], [1,4], [1,5], [4,5]])
        for key, exponent in [("diamond", 3), ("triangles", 4)]:
            adj = diagrams[key]["adj"]
            power = adj
            for _ in range(1, exponent):
                self.assertTrue(any(map(any, power)))
                power = [[sum(a*b for a,b in zip(row, col)) for col in zip(*adj)]
                         for row in power]
            self.assertFalse(any(map(any, power)))
        for name, graph in diagrams.items():
            edges = graph["edges"]
            vertices = range(4 if name in {"four", "withoutLoop"} else 6)
            adj = [[edges.count([x,y]) for y in vertices] for x in vertices]
            signed = [[int(x == u) - int(x == v) for u, v in edges] for x in vertices]
            self.assertEqual(graph["adj"], adj)
            self.assertEqual(graph["base"], [[adj[x][y]+adj[y][x] for y in vertices]
                                              for x in vertices])
            self.assertEqual(graph["signed"], signed)
            self.assertEqual(graph["binary"], [[int(x in e) for e in edges] for x in vertices])
            self.assertEqual(graph["ends"], [[e.count(x) for e in edges] for x in vertices])
            self.assertEqual(graph["laplace"], [[sum(i*j for i,j in zip(row, col))
                                                  for col in signed] for row in signed])
        self.assertEqual(diagrams["four"]["binary"][3][6], 1)
        self.assertEqual(diagrams["four"]["ends"][3][6], 2)
        minor = [row[1:] for row in diagrams["six"]["laplace"][1:]]

        def det(rows):
            if not rows:
                return 1
            return sum((-1)**j * value * det([row[:j] + row[j+1:] for row in rows[1:]])
                       for j, value in enumerate(rows[0]))

        self.assertEqual(det(minor), 66)

    def test_hamilton_cycles(self):
        self.assertEqual([g["size"] for g in self.db["tours"]], [10, 12])
        for graph in self.db["tours"]:
            n = graph["size"]
            nodes = set(range(n))
            edges = {tuple(sorted(e)) for e in graph["edges"]}
            self.assertEqual(len(edges), 3*n//2)
            missing = set(itertools.combinations(range(n), 2)) - edges
            self.assertEqual(len(graph["paths"]), len(missing))
            for path in graph["paths"]:
                self.assertCountEqual(path, nodes)
                missing.remove((path[0], path[-1]))
                for u, v in zip(path, path[1:]):
                    self.assertIn(tuple(sorted((u, v))), edges)
            self.assertFalse(missing)
            self.assertEqual(len(graph["deletions"]), 10 if n == 10 else 0)
            for index, cycle in enumerate(graph["deletions"]):
                self.assertEqual(cycle[0], cycle[-1])
                self.assertCountEqual(cycle[:-1], nodes - {index})
                for u, v in zip(cycle, cycle[1:]):
                    self.assertIn(tuple(sorted((u, v))), edges)

    def test_petersen_bijections(self):
        reference = {frozenset((i, j)) for i in range(5)
                     for i, j in [(i, (i+1)%5), (i+5, 5+(i+2)%5), (i, i+5)]}
        self.assertEqual(len(self.db["views"]), 8)
        for view in self.db["views"]:
            nodes = view["nodes"]
            self.assertCountEqual(nodes, range(10))
            self.assertCountEqual([frozenset((nodes[x], nodes[y])) for x,y in view["edges"]],
                                  reference)
        self.assertEqual(self.db["views"][2]["nodes"], list(range(10)))

    def test_line_digraphs(self):
        graphs = self.db["networks"]
        self.assertCountEqual([(g["family"], g["n"]) for g in graphs],
                              itertools.product("BK", range(1, 4)))
        for g in graphs:
            n, family = g["n"], g["family"]
            alphabet = "01" if family == "B" else "012"
            words = ["".join(w) for w in itertools.product(alphabet, repeat=n)
                     if family == "B" or all(i != j for i, j in zip(w, w[1:]))]
            self.assertCountEqual(g["vertices"], words)
            expected = [[u, v] for u in words for v in words
                        if u[1:] == v[:-1] and (family == "B" or u[-1] != v[-1])]
            self.assertCountEqual(g["edges"], expected)
            self.assertEqual(len(g["edges"]), 2 * len(words))
            dist = {(x, y): (0 if x == y else 1 if [x, y] in g["edges"] else len(words))
                    for x in words for y in words}
            for z, x, y in itertools.product(words, repeat=3):
                dist[x, y] = min(dist[x, y], dist[x, z] + dist[z, y])
            self.assertEqual(max(dist.values()), n)

    def test_figure_126(self):
        data = self.db["figure126"]
        self.assertEqual(self.db["declarations"]["Xu.Chain"]["kind"], "inductive")
        self.assertEqual(data["arcs"], [[1, 5], [5, 5], [4, 5], [3, 4], [4, 3],
                                         [5, 3], [3, 2], [2, 5], [2, 1]])
        self.assertEqual([w["edges"] for w in data["walks"]],
                         [[1, 2, 3, 3, 8, 7], [1, 2, 8, 7], [1, 8, 7],
                          [1, 2, 6, 4, 3, 6], [1, 2, 6], [1, 6], [1, 2, 6, 7, 9],
                          [1, 6, 7, 9]])
        for w in data["walks"]:
            vs, es = w["vertices"], w["edges"]
            self.assertEqual(len(vs), len(es) + 1)
            self.assertEqual(vs[0], 1)
            self.assertEqual(vs[-1], 1 if w["name"].startswith("C") else 3)
            self.assertEqual(w["directed"], w["name"] not in ["W", "T", "P"])
            for x, e, y in zip(vs, es, vs[1:]):
                arc = data["arcs"][e-1]
                if w["directed"]:
                    self.assertEqual([x, y], arc)
                else:
                    self.assertCountEqual([x, y], arc)

    def test_ramsey_witnesses(self):
        cases = [(5, 3, 3), (8, 3, 4), (13, 3, 5), (17, 4, 4)]
        self.assertEqual(len(self.db["ramsey"]), len(cases))
        for g, (n, k, l) in zip(self.db["ramsey"], cases):
            self.assertEqual(g["name"], f"r({k},{l})")
            self.assertCountEqual(g["vertices"], map(str, range(n)))
            edges = {tuple(e) for e in g["edges"]}
            self.assertEqual(len(edges), len(g["edges"]))
            for x, y in edges:
                self.assertNotEqual(x, y)
                self.assertIn((y, x), edges)
                self.assertIn(x, g["vertices"])
            for subset in itertools.combinations(g["vertices"], k):
                self.assertFalse(all(e in edges for e in itertools.combinations(subset, 2)))
            for subset in itertools.combinations(g["vertices"], l):
                self.assertTrue(any(e in edges for e in itertools.combinations(subset, 2)))

    def test_five_graphs(self):
        words = {"".join(t) for t in itertools.product("01", repeat=3)}
        kwords = {a+b+c for a,b,c in itertools.product("012", repeat=3) if a != b and b != c}
        digits = set("01234567")
        shift = lambda x, y: x[1:] == y[:2]
        specs = {
            "B": (words, True, shift),
            "K": (kwords, True, shift),
            "Q": (words, False, lambda x, y: sum(i != j for i, j in zip(x, y)) == 1),
            "D": (digits, True, lambda i, j: (int(j) - int(i)) % 8 in (1, 2)),
            "G": (digits, False, lambda i, j: abs(int(j) - int(i)) % 8 in (1, 4)),
        }
        self.assertEqual([g["name"] for g in self.db["drawings"]], list(specs))
        for graph in self.db["drawings"]:
            vertices, directed, adjacent = specs[graph["name"]]
            self.assertEqual(graph["directed"], directed)
            self.assertCountEqual(vertices, graph["vertices"])
            self.assertCountEqual([[x, y] for x in vertices for y in vertices if adjacent(x, y)],
                                  graph["edges"])


if __name__ == "__main__":
    unittest.main()
