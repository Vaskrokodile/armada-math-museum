import * as THREE from "three";
import type { Exhibit } from "../types/exhibit";

export interface BuiltSculpture {
  group: THREE.Group;
  update: (elapsed: number, dt: number) => void;
}

function makePrng(seed: number): () => number {
  let s = seed >>> 0 || 1;
  return () => {
    s ^= s << 13;
    s ^= s >>> 17;
    s ^= s << 5;
    return ((s >>> 0) % 100000) / 100000;
  };
}

interface PaletteMats {
  titanium: THREE.MeshPhysicalMaterial;
  obsidian: THREE.MeshPhysicalMaterial;
  cobalt: THREE.MeshPhysicalMaterial;
  iceGlass: THREE.MeshPhysicalMaterial;
  wire: THREE.LineBasicMaterial;
}

function createMaterials(accentShift: number, wireframe: boolean): PaletteMats {
  const cobaltHue = 0.59 + (accentShift - 0.5) * 0.04;
  const accentColor = new THREE.Color().setHSL(cobaltHue, 0.85, 0.56);

  const titanium = new THREE.MeshPhysicalMaterial({
    color: 0xdce4f0,
    metalness: 0.88,
    roughness: 0.22,
    clearcoat: 0.25,
    clearcoatRoughness: 0.2,
    wireframe,
  });

  const obsidian = new THREE.MeshPhysicalMaterial({
    color: 0x181f2c,
    metalness: 0.65,
    roughness: 0.34,
    clearcoat: 0.4,
    wireframe,
  });

  const cobalt = new THREE.MeshPhysicalMaterial({
    color: accentColor,
    metalness: 0.72,
    roughness: 0.16,
    clearcoat: 0.75,
    clearcoatRoughness: 0.12,
    wireframe,
  });

  const iceGlass = new THREE.MeshPhysicalMaterial({
    color: 0x93c5fd,
    metalness: 0.08,
    roughness: 0.1,
    transmission: 0.5,
    transparent: true,
    opacity: 0.72,
    clearcoat: 0.8,
    wireframe,
  });

  const wire = new THREE.LineBasicMaterial({
    color: 0x94a3b8,
    transparent: true,
    opacity: 0.45,
  });

  return { titanium, obsidian, cobalt, iceGlass, wire };
}

function makeStrut(a: THREE.Vector3, b: THREE.Vector3, radius: number, mat: THREE.Material): THREE.Mesh {
  const dir = new THREE.Vector3().subVectors(b, a);
  const len = Math.max(dir.length(), 0.001);
  const geo = new THREE.CylinderGeometry(radius, radius, len, 10, 1);
  const mesh = new THREE.Mesh(geo, mat);
  mesh.position.copy(a).addScaledVector(dir, 0.5);
  mesh.quaternion.setFromUnitVectors(new THREE.Vector3(0, 1, 0), dir.normalize());
  mesh.castShadow = true;
  mesh.receiveShadow = true;
  return mesh;
}

function addCast(mesh: THREE.Object3D): void {
  mesh.castShadow = true;
  mesh.receiveShadow = true;
}

export function buildSculpture(exhibit: Exhibit, wireframe = false): BuiltSculpture {
  const { family, seed, params } = exhibit.sculpture;
  const rng = makePrng(seed);
  const mats = createMaterials(params.accentShift, wireframe);
  const root = new THREE.Group();
  const dynamicParts: Array<{ obj: THREE.Object3D; speed: number; axis: "x" | "y" | "z" }> = [];
  const sym = Math.max(3, Math.min(8, params.symmetry));

  switch (family) {
    case "yang-mills-gauge": {
      // S^4 gauge fiber rings + nonabelian commutator knot + isolated discrete mass-gap halo
      const knot = new THREE.Mesh(new THREE.TorusKnotGeometry(0.68, 0.14, 160, 24, 2, 3), mats.titanium);
      addCast(knot);
      knot.position.y = 1.05;
      root.add(knot);
      dynamicParts.push({ obj: knot, speed: 0.35, axis: "y" });

      const fiberGroup = new THREE.Group();
      fiberGroup.position.y = 1.05;
      for (let i = 0; i < 3; i++) {
        const ring = new THREE.Mesh(new THREE.TorusGeometry(1.08 + i * 0.08, 0.032, 16, 80), mats.obsidian);
        ring.rotation.set(i * 0.85, i * 1.1, 0.4);
        addCast(ring);
        fiberGroup.add(ring);
      }
      root.add(fiberGroup);
      dynamicParts.push({ obj: fiberGroup, speed: -0.22, axis: "z" });

      // Isolated discrete mass-gap spectral ring floating above zero energy plane
      const gapRing = new THREE.Mesh(new THREE.TorusGeometry(0.86, 0.045, 20, 96), mats.cobalt);
      gapRing.rotation.x = Math.PI / 2;
      gapRing.position.y = 2.02;
      addCast(gapRing);
      root.add(gapRing);
      dynamicParts.push({ obj: gapRing, speed: 0.5, axis: "y" });
      break;
    }

    case "weighing-matrix": {
      // Orthogonal {-1, 0, +1} 8x8 architectural column grid tilted cleanly
      const holder = new THREE.Group();
      holder.position.y = 1.05;
      holder.rotation.set(0.28, 0.45, -0.18);
      const n = 7;
      const step = 0.27;
      const box = new THREE.BoxGeometry(0.2, 0.2, 0.2);
      const baseFrame = new THREE.Mesh(new THREE.BoxGeometry(n * step + 0.16, 0.08, n * step + 0.16), mats.obsidian);
      addCast(baseFrame);
      holder.add(baseFrame);

      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          const val = (i * j + Math.floor(rng() * 3)) % 3; // 0, 1, 2 -> -1, 0, +1
          const x = (i - (n - 1) / 2) * step;
          const z = (j - (n - 1) / 2) * step;
          if (val === 1) {
            const h = 0.35 + ((i + j) % 3) * 0.14;
            const bar = new THREE.Mesh(box, i === j ? mats.cobalt : mats.titanium);
            bar.scale.set(1, h / 0.2, 1);
            bar.position.set(x, h * 0.5 + 0.04, z);
            addCast(bar);
            holder.add(bar);
          } else if (val === 2) {
            const h = 0.3 + ((i * 2 + j) % 3) * 0.12;
            const bar = new THREE.Mesh(box, mats.obsidian);
            bar.scale.set(0.92, h / 0.2, 0.92);
            bar.position.set(x, -h * 0.5 - 0.04, z);
            addCast(bar);
            holder.add(bar);
          } else {
            const stud = new THREE.Mesh(new THREE.CylinderGeometry(0.045, 0.045, 0.12, 12), mats.cobalt);
            stud.position.set(x, 0.08, z);
            addCast(stud);
            holder.add(stud);
          }
        }
      }
      root.add(holder);
      dynamicParts.push({ obj: holder, speed: 0.24, axis: "y" });
      break;
    }

    case "projective-incidence": {
      // Pappus / Desargues collinearity configuration in R^3
      const fig = new THREE.Group();
      fig.position.y = 1.08;
      const topRail: THREE.Vector3[] = [];
      const botRail: THREE.Vector3[] = [];
      for (let i = 0; i < 3; i++) {
        const t = (i - 1) * 0.85;
        topRail.push(new THREE.Vector3(t, 0.72 + t * 0.15, -0.55 + t * 0.1));
        botRail.push(new THREE.Vector3(t, -0.68 - t * 0.12, 0.55 - t * 0.1));
      }
      fig.add(makeStrut(topRail[0], topRail[2], 0.032, mats.titanium));
      fig.add(makeStrut(botRail[0], botRail[2], 0.032, mats.titanium));

      const mids: THREE.Vector3[] = [];
      for (let i = 0; i < 3; i++) {
        for (let j = 0; j < 3; j++) {
          if (i === j) continue;
          fig.add(makeStrut(topRail[i], botRail[j], 0.015, mats.obsidian));
        }
        const spA = new THREE.Mesh(new THREE.SphereGeometry(0.085, 20, 16), mats.titanium);
        spA.position.copy(topRail[i]);
        const spB = new THREE.Mesh(new THREE.SphereGeometry(0.085, 20, 16), mats.titanium);
        spB.position.copy(botRail[i]);
        addCast(spA);
        addCast(spB);
        fig.add(spA, spB);

        const mid = new THREE.Vector3().lerpVectors(topRail[(i + 1) % 3], botRail[(i + 2) % 3], 0.5);
        mids.push(mid);
        const node = new THREE.Mesh(new THREE.OctahedronGeometry(0.095, 0), mats.cobalt);
        node.position.copy(mid);
        addCast(node);
        fig.add(node);
      }
      // Collinear Pappus axis
      fig.add(makeStrut(mids[0].clone().multiplyScalar(1.45), mids[2].clone().multiplyScalar(1.45), 0.036, mats.cobalt));
      root.add(fig);
      dynamicParts.push({ obj: fig, speed: 0.28, axis: "y" });
      break;
    }

    case "affine-plane-design": {
      // 5x5 AG(2,5) resolvable design lattice + pencil rings
      const fig = new THREE.Group();
      fig.position.y = 1.08;
      const n = 5;
      const s = 0.34;
      const sph = new THREE.SphereGeometry(0.068, 16, 14);
      for (let x = 0; x < n; x++) {
        for (let y = 0; y < n; y++) {
          const isDiag = (x + 2 * y) % 5 === 0;
          const m = new THREE.Mesh(sph, isDiag ? mats.cobalt : mats.titanium);
          const height = ((x * 2 + y) % 5) * 0.11 - 0.22;
          m.position.set((x - 2) * s, height, (y - 2) * s);
          addCast(m);
          fig.add(m);
        }
      }
      for (let k = 0; k < 3; k++) {
        const ring = new THREE.Mesh(new THREE.TorusGeometry(1.12, 0.022, 14, 72), k === 1 ? mats.cobalt : mats.obsidian);
        ring.rotation.set(Math.PI / 3 + k * 0.45, k * 0.65, 0);
        addCast(ring);
        fig.add(ring);
      }
      root.add(fig);
      dynamicParts.push({ obj: fig, speed: 0.26, axis: "y" });
      break;
    }

    case "prime-helix": {
      // Logarithmic prime-gap helix with glowing cobalt prime spheres
      const helix = new THREE.Group();
      helix.position.y = 0.22;
      const pts: THREE.Vector3[] = [];
      const turns = 3.2;
      const total = 140;
      for (let i = 0; i <= total; i++) {
        const t = i / total;
        const angle = t * Math.PI * 2 * turns;
        const rad = 0.45 + 0.65 * Math.sin(t * Math.PI * 0.85);
        pts.push(new THREE.Vector3(Math.cos(angle) * rad, t * 1.75, Math.sin(angle) * rad));
      }
      const curve = new THREE.CatmullRomCurve3(pts);
      const tube = new THREE.Mesh(new THREE.TubeGeometry(curve, 160, 0.042, 14, false), mats.titanium);
      addCast(tube);
      helix.add(tube);

      const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43];
      for (const p of primes) {
        const t = Math.min(0.98, p / 46);
        const pos = curve.getPointAt(t);
        const node = new THREE.Mesh(new THREE.SphereGeometry(0.075, 16, 14), p % 4 === 1 ? mats.cobalt : mats.obsidian);
        node.position.copy(pos);
        addCast(node);
        helix.add(node);
      }
      root.add(helix);
      dynamicParts.push({ obj: helix, speed: 0.3, axis: "y" });
      break;
    }

    case "digit-automaton": {
      // Concentric radix rings with radial spokes
      const asm = new THREE.Group();
      asm.position.y = 1.08;
      const radii = [0.46, 0.78, 1.08];
      radii.forEach((r, idx) => {
        const sub = new THREE.Group();
        const torus = new THREE.Mesh(
          new THREE.TorusGeometry(r, 0.045 - idx * 0.008, 18, 72),
          idx === 1 ? mats.cobalt : idx === 0 ? mats.titanium : mats.obsidian
        );
        addCast(torus);
        sub.add(torus);
        const count = 6 + idx * 4;
        for (let k = 0; k < count; k++) {
          const a = (k / count) * Math.PI * 2;
          const tooth = new THREE.Mesh(new THREE.BoxGeometry(0.06, 0.14, 0.06), mats.titanium);
          tooth.position.set(Math.cos(a) * r, Math.sin(a) * r, 0);
          tooth.rotation.z = a;
          addCast(tooth);
          sub.add(tooth);
        }
        sub.rotation.set(0.35 * idx, 0.45 * (2 - idx), 0.2);
        asm.add(sub);
        dynamicParts.push({ obj: sub, speed: (idx % 2 === 0 ? 1 : -1) * (0.28 + idx * 0.08), axis: "z" });
      });
      const core = new THREE.Mesh(new THREE.OctahedronGeometry(0.24, 1), mats.iceGlass);
      addCast(core);
      asm.add(core);
      root.add(asm);
      break;
    }

    case "sequence-wave": {
      // Standing dual-harmonic interference braid
      const wave = new THREE.Group();
      wave.position.y = 1.08;
      for (let strand = 0; strand < 2; strand++) {
        const pts: THREE.Vector3[] = [];
        const freq = sym + strand;
        for (let i = 0; i <= 140; i++) {
          const u = (i / 140) * Math.PI * 2;
          const R = 0.82;
          const r = 0.28 * Math.cos(freq * u + strand * 1.4);
          pts.push(
            new THREE.Vector3(
              (R + r) * Math.cos(u),
              0.42 * Math.sin(freq * u + strand * Math.PI * 0.5),
              (R + r) * Math.sin(u)
            )
          );
        }
        const curve = new THREE.CatmullRomCurve3(pts, true);
        const mesh = new THREE.Mesh(
          new THREE.TubeGeometry(curve, 180, 0.048, 16, true),
          strand === 0 ? mats.titanium : mats.cobalt
        );
        addCast(mesh);
        wave.add(mesh);
      }
      const centerDisc = new THREE.Mesh(new THREE.CylinderGeometry(0.58, 0.58, 0.04, 48), mats.iceGlass);
      addCast(centerDisc);
      wave.add(centerDisc);
      root.add(wave);
      dynamicParts.push({ obj: wave, speed: 0.26, axis: "y" });
      break;
    }

    case "graph-polyhedron": {
      // Geodesic icosahedral strut network with chromatic vertices
      const grp = new THREE.Group();
      grp.position.y = 1.08;
      const ico = new THREE.IcosahedronGeometry(0.95, 0);
      const posAttr = ico.getAttribute("position");
      const verts: THREE.Vector3[] = [];
      for (let i = 0; i < posAttr.count; i++) {
        const v = new THREE.Vector3(posAttr.getX(i), posAttr.getY(i), posAttr.getZ(i));
        if (!verts.some((u) => u.distanceTo(v) < 0.01)) {
          verts.push(v);
        }
      }
      ico.dispose();

      verts.forEach((v, idx) => {
        const sphere = new THREE.Mesh(new THREE.SphereGeometry(0.09, 18, 16), idx % 2 === 0 ? mats.cobalt : mats.titanium);
        sphere.position.copy(v);
        addCast(sphere);
        grp.add(sphere);
      });

      for (let i = 0; i < verts.length; i++) {
        for (let j = i + 1; j < verts.length; j++) {
          const d = verts[i].distanceTo(verts[j]);
          if (d < 1.12) {
            grp.add(makeStrut(verts[i], verts[j], 0.026, (i + j) % 3 === 0 ? mats.cobalt : mats.obsidian));
          }
        }
      }
      const inner = new THREE.Mesh(new THREE.IcosahedronGeometry(0.45, 0), mats.iceGlass);
      addCast(inner);
      grp.add(inner);
      root.add(grp);
      dynamicParts.push({ obj: grp, speed: 0.25, axis: "y" });
      break;
    }

    case "kakeya-needle": {
      // Directional Besicovitch needle fan sweeping S^2 directions
      const fan = new THREE.Group();
      fan.position.y = 1.08;
      const count = 24;
      const needleGeo = new THREE.CylinderGeometry(0.018, 0.018, 1.9, 10);
      for (let i = 0; i < count; i++) {
        const theta = (i / count) * Math.PI * 2;
        const phi = 0.55 * Math.sin(theta * 3 + rng());
        const needle = new THREE.Mesh(needleGeo, i % 4 === 0 ? mats.cobalt : i % 2 === 0 ? mats.titanium : mats.obsidian);
        needle.rotation.set(phi, theta, Math.PI * 0.25 + 0.3 * Math.cos(theta * 2));
        addCast(needle);
        fan.add(needle);
      }
      const meridian = new THREE.Mesh(new THREE.TorusGeometry(1.02, 0.026, 16, 80), mats.iceGlass);
      meridian.rotation.x = Math.PI / 2;
      addCast(meridian);
      fan.add(meridian);
      root.add(fan);
      dynamicParts.push({ obj: fan, speed: 0.25, axis: "y" });
      break;
    }

    case "harmonic-saddle": {
      // Ruled saddle ribs enclosed in an L-infinity cube frame
      const sat = new THREE.Group();
      sat.position.y = 1.08;
      const grid = 8;
      const half = 0.85;
      for (let i = 0; i <= grid; i++) {
        const u = -half + (i / grid) * (2 * half);
        const pts1: THREE.Vector3[] = [];
        const pts2: THREE.Vector3[] = [];
        for (let j = 0; j <= 16; j++) {
          const v = -half + (j / 16) * (2 * half);
          pts1.push(new THREE.Vector3(u, 0.55 * (u * u - v * v), v));
          pts2.push(new THREE.Vector3(v, 0.55 * (v * v - u * u), u));
        }
        const c1 = new THREE.CatmullRomCurve3(pts1);
        const c2 = new THREE.CatmullRomCurve3(pts2);
        const m1 = new THREE.Mesh(new THREE.TubeGeometry(c1, 24, 0.018, 8, false), i === grid / 2 ? mats.cobalt : mats.titanium);
        const m2 = new THREE.Mesh(new THREE.TubeGeometry(c2, 24, 0.016, 8, false), mats.obsidian);
        addCast(m1);
        addCast(m2);
        sat.add(m1, m2);
      }
      const cubeFrame = new THREE.LineSegments(
        new THREE.EdgesGeometry(new THREE.BoxGeometry(1.85, 1.45, 1.85)),
        mats.wire
      );
      sat.add(cubeFrame);
      root.add(sat);
      dynamicParts.push({ obj: sat, speed: 0.24, axis: "y" });
      break;
    }

    case "hyperbolic-tiling": {
      // Poincare disk boundary + geodesic saddle arches
      const hyp = new THREE.Group();
      hyp.position.y = 0.98;
      const rim = new THREE.Mesh(new THREE.TorusGeometry(1.1, 0.036, 18, 88), mats.obsidian);
      rim.rotation.x = Math.PI / 2;
      addCast(rim);
      hyp.add(rim);

      const nArcs = sym * 2;
      for (let i = 0; i < nArcs; i++) {
        const a1 = (i / nArcs) * Math.PI * 2;
        const a2 = a1 + Math.PI * (0.42 + 0.18 * ((i % 3) / 2));
        const p1 = new THREE.Vector3(Math.cos(a1) * 1.08, 0, Math.sin(a1) * 1.08);
        const p2 = new THREE.Vector3(Math.cos(a2) * 1.08, 0, Math.sin(a2) * 1.08);
        const mid = new THREE.Vector3().addVectors(p1, p2).multiplyScalar(0.32);
        mid.y = (i % 2 === 0 ? 0.68 : 0.42) + 0.15 * Math.sin(i);
        const curve = new THREE.QuadraticBezierCurve3(p1, mid, p2);
        const arch = new THREE.Mesh(
          new THREE.TubeGeometry(curve, 32, 0.022, 10, false),
          i % 3 === 0 ? mats.cobalt : mats.titanium
        );
        addCast(arch);
        hyp.add(arch);
      }
      const dome = new THREE.Mesh(new THREE.SphereGeometry(0.28, 24, 20), mats.iceGlass);
      dome.position.y = 0.38;
      addCast(dome);
      hyp.add(dome);
      root.add(hyp);
      dynamicParts.push({ obj: hyp, speed: 0.25, axis: "y" });
      break;
    }

    case "complexity-circuit": {
      // Orthogonal stacked Boolean circuit / matrix slices
      const ckt = new THREE.Group();
      ckt.position.y = 1.05;
      const layers = 4;
      for (let l = 0; l < layers; l++) {
        const y = (l - 1.5) * 0.38;
        const plate = new THREE.Mesh(
          new THREE.BoxGeometry(1.5 - l * 0.16, 0.045, 1.5 - l * 0.16),
          l === 1 ? mats.iceGlass : mats.obsidian
        );
        plate.position.y = y;
        addCast(plate);
        ckt.add(plate);
        if (l < layers - 1) {
          for (let c = 0; c < 4; c++) {
            const sx = c < 2 ? -0.45 : 0.45;
            const sz = c % 2 === 0 ? -0.45 : 0.45;
            const via = new THREE.Mesh(new THREE.CylinderGeometry(0.028, 0.028, 0.38, 12), c === l ? mats.cobalt : mats.titanium);
            via.position.set(sx, y + 0.19, sz);
            addCast(via);
            ckt.add(via);
          }
        }
      }
      const diag = makeStrut(new THREE.Vector3(-0.78, -0.7, -0.78), new THREE.Vector3(0.78, 0.7, 0.78), 0.032, mats.cobalt);
      ckt.add(diag);
      root.add(ckt);
      dynamicParts.push({ obj: ckt, speed: 0.26, axis: "y" });
      break;
    }

    case "inscribed-manifold": {
      // Smooth Jordan space curve cradling an inscribed titanium square
      const man = new THREE.Group();
      man.position.y = 1.08;
      const pts: THREE.Vector3[] = [];
      for (let i = 0; i <= 140; i++) {
        const t = (i / 140) * Math.PI * 2;
        pts.push(
          new THREE.Vector3(
            0.95 * Math.cos(t) + 0.18 * Math.cos(3 * t),
            0.32 * Math.sin(2 * t),
            0.95 * Math.sin(t) - 0.18 * Math.sin(3 * t)
          )
        );
      }
      const curve = new THREE.CatmullRomCurve3(pts, true);
      const loopMesh = new THREE.Mesh(new THREE.TubeGeometry(curve, 160, 0.046, 16, true), mats.obsidian);
      addCast(loopMesh);
      man.add(loopMesh);

      const sq = [0, 0.25, 0.5, 0.75].map((u) => curve.getPointAt(u));
      for (let i = 0; i < 4; i++) {
        man.add(makeStrut(sq[i], sq[(i + 1) % 4], 0.034, mats.cobalt));
        const pin = new THREE.Mesh(new THREE.SphereGeometry(0.078, 16, 14), mats.titanium);
        pin.position.copy(sq[i]);
        addCast(pin);
        man.add(pin);
      }
      root.add(man);
      dynamicParts.push({ obj: man, speed: 0.3, axis: "y" });
      break;
    }

    case "diophantine-lattice": {
      // Integral lattice intersection pillars with exponential Diophantine sweep
      const dio = new THREE.Group();
      dio.position.y = 0.24;
      const archPts: THREE.Vector3[] = [];
      for (let i = 0; i <= 40; i++) {
        const x = -0.95 + (i / 40) * 1.9;
        archPts.push(new THREE.Vector3(x, 0.25 + 1.35 * (1 - x * x), 0.15 * Math.sin(x * 3)));
      }
      const archCurve = new THREE.CatmullRomCurve3(archPts);
      const archTube = new THREE.Mesh(new THREE.TubeGeometry(archCurve, 64, 0.036, 14, false), mats.cobalt);
      addCast(archTube);
      dio.add(archTube);

      for (let i = -2; i <= 2; i++) {
        for (let j = -1; j <= 1; j++) {
          const h = 0.25 + ((Math.abs(i * 3 + j * 2) % 4) + 1) * 0.26;
          const col = new THREE.Mesh(
            new THREE.CylinderGeometry(0.055, 0.055, h, 14),
            j === 0 && Math.abs(i) === 1 ? mats.cobalt : mats.titanium
          );
          col.position.set(i * 0.38, h * 0.5, j * 0.42);
          addCast(col);
          dio.add(col);
        }
      }
      root.add(dio);
      dynamicParts.push({ obj: dio, speed: 0.24, axis: "y" });
      break;
    }

    case "combinatorial-simplicial": {
      // Nested isometric octahedra / polytope facets
      const poly = new THREE.Group();
      poly.position.y = 1.08;
      const outer = new THREE.Mesh(new THREE.OctahedronGeometry(0.96, 0), mats.iceGlass);
      addCast(outer);
      poly.add(outer);

      const cage = new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.OctahedronGeometry(1.06, 0)), mats.wire);
      poly.add(cage);

      const mid = new THREE.Mesh(new THREE.BoxGeometry(0.76, 0.76, 0.76), mats.titanium);
      mid.rotation.set(Math.PI / 4, Math.PI / 4, 0);
      addCast(mid);
      poly.add(mid);
      dynamicParts.push({ obj: mid, speed: -0.35, axis: "y" });

      const core = new THREE.Mesh(new THREE.OctahedronGeometry(0.42, 0), mats.cobalt);
      addCast(core);
      poly.add(core);

      root.add(poly);
      dynamicParts.push({ obj: poly, speed: 0.26, axis: "y" });
      break;
    }

    case "spectral-torus":
    default: {
      // Coupled harmonic spectral torus with phase nodes
      const spec = new THREE.Group();
      spec.position.y = 1.08;
      const p = 2 + (seed % 2);
      const q = 3 + (seed % 3);
      const tk = new THREE.Mesh(new THREE.TorusKnotGeometry(0.66, 0.11, 160, 22, p, q), mats.titanium);
      addCast(tk);
      spec.add(tk);

      const halo = new THREE.Mesh(new THREE.TorusGeometry(1.05, 0.028, 16, 84), mats.cobalt);
      halo.rotation.x = Math.PI / 2;
      addCast(halo);
      spec.add(halo);

      for (let i = 0; i < 6; i++) {
        const a = (i / 6) * Math.PI * 2;
        const node = new THREE.Mesh(new THREE.SphereGeometry(0.068, 14, 12), mats.cobalt);
        node.position.set(Math.cos(a) * 1.05, 0, Math.sin(a) * 1.05);
        addCast(node);
        spec.add(node);
      }
      root.add(spec);
      dynamicParts.push({ obj: spec, speed: 0.28, axis: "y" });
      break;
    }
  }

  return {
    group: root,
    update: (_elapsed: number, dt: number) => {
      for (const part of dynamicParts) {
        part.obj.rotation[part.axis] += dt * part.speed;
      }
    },
  };
}
