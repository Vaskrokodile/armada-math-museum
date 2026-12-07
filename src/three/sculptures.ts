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

interface GalleryMats {
  primary: THREE.MeshPhysicalMaterial;
  secondary: THREE.MeshPhysicalMaterial;
  vermilion: THREE.MeshPhysicalMaterial;
  frostedGlass: THREE.MeshPhysicalMaterial;
  wire: THREE.LineBasicMaterial;
}

function createGalleryMaterials(seed: number, wireframe: boolean): GalleryMats {
  const stone = new THREE.MeshPhysicalMaterial({
    color: 0xe8e6e0,
    metalness: 0.05,
    roughness: 0.56,
    clearcoat: 0.1,
    clearcoatRoughness: 0.35,
    wireframe,
  });

  const graphite = new THREE.MeshPhysicalMaterial({
    color: 0x1b1d22,
    metalness: 0.72,
    roughness: 0.28,
    clearcoat: 0.35,
    clearcoatRoughness: 0.2,
    wireframe,
  });

  const aluminum = new THREE.MeshPhysicalMaterial({
    color: 0xc2c7cf,
    metalness: 0.88,
    roughness: 0.22,
    clearcoat: 0.2,
    clearcoatRoughness: 0.2,
    wireframe,
  });

  const vermilion = new THREE.MeshPhysicalMaterial({
    color: 0xd9381e,
    metalness: 0.18,
    roughness: 0.22,
    clearcoat: 0.85,
    clearcoatRoughness: 0.12,
    wireframe,
  });

  const frostedGlass = new THREE.MeshPhysicalMaterial({
    color: 0xe6e9ee,
    metalness: 0.06,
    roughness: 0.14,
    transmission: 0.55,
    transparent: true,
    opacity: 0.76,
    clearcoat: 0.7,
    wireframe,
  });

  const wire = new THREE.LineBasicMaterial({
    color: 0x525252,
    transparent: true,
    opacity: 0.45,
  });

  const variant = seed % 3;
  if (variant === 0) {
    return { primary: stone, secondary: graphite, vermilion, frostedGlass, wire };
  }
  if (variant === 1) {
    return { primary: aluminum, secondary: graphite, vermilion, frostedGlass, wire };
  }
  return { primary: graphite, secondary: aluminum, vermilion, frostedGlass, wire };
}

function makeStrut(a: THREE.Vector3, b: THREE.Vector3, radius: number, mat: THREE.Material): THREE.Mesh {
  const dir = new THREE.Vector3().subVectors(b, a);
  const len = Math.max(dir.length(), 0.001);
  const geo = new THREE.CylinderGeometry(radius, radius, len, 12, 1);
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
  const mats = createGalleryMaterials(seed, wireframe);
  const root = new THREE.Group();
  const dynamicParts: Array<{ obj: THREE.Object3D; speed: number; axis: "x" | "y" | "z" }> = [];
  const sym = Math.max(3, Math.min(8, params.symmetry));

  switch (family) {
    case "yang-mills-gauge": {
      const knot = new THREE.Mesh(new THREE.TorusKnotGeometry(0.68, 0.145, 180, 26, 2, 3), mats.primary);
      addCast(knot);
      knot.position.y = 0.98;
      root.add(knot);
      dynamicParts.push({ obj: knot, speed: 0.3, axis: "y" });

      const fiberGroup = new THREE.Group();
      fiberGroup.position.y = 0.98;
      for (let i = 0; i < 3; i++) {
        const ring = new THREE.Mesh(new THREE.TorusGeometry(1.08 + i * 0.08, 0.03, 18, 88), mats.secondary);
        ring.rotation.set(i * 0.85, i * 1.1, 0.4);
        addCast(ring);
        fiberGroup.add(ring);
      }
      root.add(fiberGroup);
      dynamicParts.push({ obj: fiberGroup, speed: -0.2, axis: "z" });

      const gapRing = new THREE.Mesh(new THREE.TorusGeometry(0.84, 0.044, 20, 96), mats.vermilion);
      gapRing.rotation.x = Math.PI / 2;
      gapRing.position.y = 1.94;
      addCast(gapRing);
      root.add(gapRing);
      dynamicParts.push({ obj: gapRing, speed: 0.45, axis: "y" });
      break;
    }

    case "weighing-matrix": {
      const holder = new THREE.Group();
      holder.position.y = 0.96;
      holder.rotation.set(0.28, 0.45, -0.18);
      const n = 7;
      const step = 0.27;
      const box = new THREE.BoxGeometry(0.2, 0.2, 0.2);
      const baseFrame = new THREE.Mesh(new THREE.BoxGeometry(n * step + 0.16, 0.08, n * step + 0.16), mats.secondary);
      addCast(baseFrame);
      holder.add(baseFrame);

      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          const val = (i * j + Math.floor(rng() * 3)) % 3;
          const x = (i - (n - 1) / 2) * step;
          const z = (j - (n - 1) / 2) * step;
          if (val === 1) {
            const h = 0.35 + ((i + j) % 3) * 0.14;
            const bar = new THREE.Mesh(box, i === j ? mats.vermilion : mats.primary);
            bar.scale.set(1, h / 0.2, 1);
            bar.position.set(x, h * 0.5 + 0.04, z);
            addCast(bar);
            holder.add(bar);
          } else if (val === 2) {
            const h = 0.3 + ((i * 2 + j) % 3) * 0.12;
            const bar = new THREE.Mesh(box, mats.secondary);
            bar.scale.set(0.92, h / 0.2, 0.92);
            bar.position.set(x, -h * 0.5 - 0.04, z);
            addCast(bar);
            holder.add(bar);
          } else {
            const stud = new THREE.Mesh(new THREE.CylinderGeometry(0.045, 0.045, 0.12, 14), mats.vermilion);
            stud.position.set(x, 0.08, z);
            addCast(stud);
            holder.add(stud);
          }
        }
      }
      root.add(holder);
      dynamicParts.push({ obj: holder, speed: 0.22, axis: "y" });
      break;
    }

    case "projective-incidence": {
      const fig = new THREE.Group();
      fig.position.y = 1.02;
      const topRail: THREE.Vector3[] = [];
      const botRail: THREE.Vector3[] = [];
      for (let i = 0; i < 3; i++) {
        const t = (i - 1) * 0.85;
        topRail.push(new THREE.Vector3(t, 0.72 + t * 0.15, -0.55 + t * 0.1));
        botRail.push(new THREE.Vector3(t, -0.68 - t * 0.12, 0.55 - t * 0.1));
      }
      fig.add(makeStrut(topRail[0], topRail[2], 0.032, mats.primary));
      fig.add(makeStrut(botRail[0], botRail[2], 0.032, mats.primary));

      const mids: THREE.Vector3[] = [];
      for (let i = 0; i < 3; i++) {
        for (let j = 0; j < 3; j++) {
          if (i === j) continue;
          fig.add(makeStrut(topRail[i], botRail[j], 0.015, mats.secondary));
        }
        const spA = new THREE.Mesh(new THREE.SphereGeometry(0.085, 22, 18), mats.primary);
        spA.position.copy(topRail[i]);
        const spB = new THREE.Mesh(new THREE.SphereGeometry(0.085, 22, 18), mats.primary);
        spB.position.copy(botRail[i]);
        addCast(spA);
        addCast(spB);
        fig.add(spA, spB);

        const mid = new THREE.Vector3().lerpVectors(topRail[(i + 1) % 3], botRail[(i + 2) % 3], 0.5);
        mids.push(mid);
        const node = new THREE.Mesh(new THREE.OctahedronGeometry(0.095, 0), mats.vermilion);
        node.position.copy(mid);
        addCast(node);
        fig.add(node);
      }
      fig.add(makeStrut(mids[0].clone().multiplyScalar(1.45), mids[2].clone().multiplyScalar(1.45), 0.036, mats.vermilion));
      root.add(fig);
      dynamicParts.push({ obj: fig, speed: 0.25, axis: "y" });
      break;
    }

    case "affine-plane-design": {
      const fig = new THREE.Group();
      fig.position.y = 1.02;
      const n = 5;
      const s = 0.34;
      const sph = new THREE.SphereGeometry(0.068, 18, 14);
      for (let x = 0; x < n; x++) {
        for (let y = 0; y < n; y++) {
          const isDiag = (x + 2 * y) % 5 === 0;
          const m = new THREE.Mesh(sph, isDiag ? mats.vermilion : mats.secondary);
          const height = ((x * 2 + y) % 5) * 0.11 - 0.22;
          m.position.set((x - 2) * s, height, (y - 2) * s);
          addCast(m);
          fig.add(m);
        }
      }
      for (let k = 0; k < 3; k++) {
        const ring = new THREE.Mesh(new THREE.TorusGeometry(1.12, 0.022, 14, 72), k === 1 ? mats.vermilion : mats.primary);
        ring.rotation.set(Math.PI / 3 + k * 0.45, k * 0.65, 0);
        addCast(ring);
        fig.add(ring);
      }
      root.add(fig);
      dynamicParts.push({ obj: fig, speed: 0.24, axis: "y" });
      break;
    }

    case "prime-helix": {
      const helix = new THREE.Group();
      helix.position.y = 0.18;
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
      const tube = new THREE.Mesh(new THREE.TubeGeometry(curve, 160, 0.044, 16, false), mats.primary);
      addCast(tube);
      helix.add(tube);

      const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43];
      for (const p of primes) {
        const t = Math.min(0.98, p / 46);
        const pos = curve.getPointAt(t);
        const node = new THREE.Mesh(new THREE.SphereGeometry(0.075, 18, 16), p % 4 === 1 ? mats.vermilion : mats.secondary);
        node.position.copy(pos);
        addCast(node);
        helix.add(node);
      }
      root.add(helix);
      dynamicParts.push({ obj: helix, speed: 0.28, axis: "y" });
      break;
    }

    case "digit-automaton": {
      const asm = new THREE.Group();
      asm.position.y = 1.02;
      const radii = [0.46, 0.78, 1.08];
      radii.forEach((r, idx) => {
        const sub = new THREE.Group();
        const torus = new THREE.Mesh(
          new THREE.TorusGeometry(r, 0.045 - idx * 0.008, 18, 72),
          idx === 1 ? mats.vermilion : idx === 0 ? mats.primary : mats.secondary
        );
        addCast(torus);
        sub.add(torus);
        const count = 6 + idx * 4;
        for (let k = 0; k < count; k++) {
          const a = (k / count) * Math.PI * 2;
          const tooth = new THREE.Mesh(new THREE.BoxGeometry(0.06, 0.14, 0.06), mats.primary);
          tooth.position.set(Math.cos(a) * r, Math.sin(a) * r, 0);
          tooth.rotation.z = a;
          addCast(tooth);
          sub.add(tooth);
        }
        sub.rotation.set(0.35 * idx, 0.45 * (2 - idx), 0.2);
        asm.add(sub);
        dynamicParts.push({ obj: sub, speed: (idx % 2 === 0 ? 1 : -1) * (0.24 + idx * 0.07), axis: "z" });
      });
      const core = new THREE.Mesh(new THREE.OctahedronGeometry(0.24, 1), mats.frostedGlass);
      addCast(core);
      asm.add(core);
      root.add(asm);
      break;
    }

    case "sequence-wave": {
      const wave = new THREE.Group();
      wave.position.y = 1.02;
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
          strand === 0 ? mats.secondary : mats.vermilion
        );
        addCast(mesh);
        wave.add(mesh);
      }
      const centerDisc = new THREE.Mesh(new THREE.CylinderGeometry(0.58, 0.58, 0.04, 48), mats.frostedGlass);
      addCast(centerDisc);
      wave.add(centerDisc);
      root.add(wave);
      dynamicParts.push({ obj: wave, speed: 0.24, axis: "y" });
      break;
    }

    case "graph-polyhedron": {
      const grp = new THREE.Group();
      grp.position.y = 1.02;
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
        const sphere = new THREE.Mesh(new THREE.SphereGeometry(0.09, 20, 16), idx % 3 === 0 ? mats.vermilion : mats.secondary);
        sphere.position.copy(v);
        addCast(sphere);
        grp.add(sphere);
      });

      for (let i = 0; i < verts.length; i++) {
        for (let j = i + 1; j < verts.length; j++) {
          const d = verts[i].distanceTo(verts[j]);
          if (d < 1.12) {
            grp.add(makeStrut(verts[i], verts[j], 0.026, (i + j) % 4 === 0 ? mats.vermilion : mats.primary));
          }
        }
      }
      const inner = new THREE.Mesh(new THREE.IcosahedronGeometry(0.45, 0), mats.frostedGlass);
      addCast(inner);
      grp.add(inner);
      root.add(grp);
      dynamicParts.push({ obj: grp, speed: 0.22, axis: "y" });
      break;
    }

    case "kakeya-needle": {
      const fan = new THREE.Group();
      fan.position.y = 1.02;
      const count = 24;
      const needleGeo = new THREE.CylinderGeometry(0.018, 0.018, 1.9, 10);
      for (let i = 0; i < count; i++) {
        const theta = (i / count) * Math.PI * 2;
        const phi = 0.55 * Math.sin(theta * 3 + rng());
        const needle = new THREE.Mesh(needleGeo, i % 5 === 0 ? mats.vermilion : i % 2 === 0 ? mats.secondary : mats.primary);
        needle.rotation.set(phi, theta, Math.PI * 0.25 + 0.3 * Math.cos(theta * 2));
        addCast(needle);
        fan.add(needle);
      }
      const meridian = new THREE.Mesh(new THREE.TorusGeometry(1.02, 0.026, 16, 80), mats.frostedGlass);
      meridian.rotation.x = Math.PI / 2;
      addCast(meridian);
      fan.add(meridian);
      root.add(fan);
      dynamicParts.push({ obj: fan, speed: 0.24, axis: "y" });
      break;
    }

    case "harmonic-saddle": {
      const sat = new THREE.Group();
      sat.position.y = 1.02;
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
        const m1 = new THREE.Mesh(new THREE.TubeGeometry(c1, 24, 0.02, 10, false), i === grid / 2 ? mats.vermilion : mats.primary);
        const m2 = new THREE.Mesh(new THREE.TubeGeometry(c2, 24, 0.018, 10, false), mats.secondary);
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
      dynamicParts.push({ obj: sat, speed: 0.22, axis: "y" });
      break;
    }

    case "hyperbolic-tiling": {
      const hyp = new THREE.Group();
      hyp.position.y = 0.92;
      const rim = new THREE.Mesh(new THREE.TorusGeometry(1.1, 0.038, 18, 88), mats.secondary);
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
          new THREE.TubeGeometry(curve, 32, 0.024, 12, false),
          i % 4 === 0 ? mats.vermilion : mats.primary
        );
        addCast(arch);
        hyp.add(arch);
      }
      const dome = new THREE.Mesh(new THREE.SphereGeometry(0.28, 24, 20), mats.frostedGlass);
      dome.position.y = 0.38;
      addCast(dome);
      hyp.add(dome);
      root.add(hyp);
      dynamicParts.push({ obj: hyp, speed: 0.24, axis: "y" });
      break;
    }

    case "complexity-circuit": {
      const ckt = new THREE.Group();
      ckt.position.y = 0.98;
      const layers = 4;
      for (let l = 0; l < layers; l++) {
        const y = (l - 1.5) * 0.38;
        const plate = new THREE.Mesh(
          new THREE.BoxGeometry(1.5 - l * 0.16, 0.045, 1.5 - l * 0.16),
          l === 1 ? mats.frostedGlass : mats.secondary
        );
        plate.position.y = y;
        addCast(plate);
        ckt.add(plate);
        if (l < layers - 1) {
          for (let c = 0; c < 4; c++) {
            const sx = c < 2 ? -0.45 : 0.45;
            const sz = c % 2 === 0 ? -0.45 : 0.45;
            const via = new THREE.Mesh(new THREE.CylinderGeometry(0.028, 0.028, 0.38, 12), c === l ? mats.vermilion : mats.primary);
            via.position.set(sx, y + 0.19, sz);
            addCast(via);
            ckt.add(via);
          }
        }
      }
      const diag = makeStrut(new THREE.Vector3(-0.78, -0.7, -0.78), new THREE.Vector3(0.78, 0.7, 0.78), 0.032, mats.vermilion);
      ckt.add(diag);
      root.add(ckt);
      dynamicParts.push({ obj: ckt, speed: 0.24, axis: "y" });
      break;
    }

    case "inscribed-manifold": {
      const man = new THREE.Group();
      man.position.y = 1.02;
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
      const loopMesh = new THREE.Mesh(new THREE.TubeGeometry(curve, 160, 0.046, 16, true), mats.secondary);
      addCast(loopMesh);
      man.add(loopMesh);

      const sq = [0, 0.25, 0.5, 0.75].map((u) => curve.getPointAt(u));
      for (let i = 0; i < 4; i++) {
        man.add(makeStrut(sq[i], sq[(i + 1) % 4], 0.034, mats.vermilion));
        const pin = new THREE.Mesh(new THREE.SphereGeometry(0.078, 18, 14), mats.primary);
        pin.position.copy(sq[i]);
        addCast(pin);
        man.add(pin);
      }
      root.add(man);
      dynamicParts.push({ obj: man, speed: 0.26, axis: "y" });
      break;
    }

    case "diophantine-lattice": {
      const dio = new THREE.Group();
      dio.position.y = 0.2;
      const archPts: THREE.Vector3[] = [];
      for (let i = 0; i <= 40; i++) {
        const x = -0.95 + (i / 40) * 1.9;
        archPts.push(new THREE.Vector3(x, 0.25 + 1.35 * (1 - x * x), 0.15 * Math.sin(x * 3)));
      }
      const archCurve = new THREE.CatmullRomCurve3(archPts);
      const archTube = new THREE.Mesh(new THREE.TubeGeometry(archCurve, 64, 0.036, 14, false), mats.vermilion);
      addCast(archTube);
      dio.add(archTube);

      for (let i = -2; i <= 2; i++) {
        for (let j = -1; j <= 1; j++) {
          const h = 0.25 + ((Math.abs(i * 3 + j * 2) % 4) + 1) * 0.26;
          const col = new THREE.Mesh(
            new THREE.CylinderGeometry(0.055, 0.055, h, 16),
            j === 0 && Math.abs(i) === 1 ? mats.vermilion : mats.secondary
          );
          col.position.set(i * 0.38, h * 0.5, j * 0.42);
          addCast(col);
          dio.add(col);
        }
      }
      root.add(dio);
      dynamicParts.push({ obj: dio, speed: 0.22, axis: "y" });
      break;
    }

    case "combinatorial-simplicial": {
      const poly = new THREE.Group();
      poly.position.y = 1.02;
      const outer = new THREE.Mesh(new THREE.OctahedronGeometry(0.96, 0), mats.frostedGlass);
      addCast(outer);
      poly.add(outer);

      const cage = new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.OctahedronGeometry(1.06, 0)), mats.wire);
      poly.add(cage);

      const mid = new THREE.Mesh(new THREE.BoxGeometry(0.76, 0.76, 0.76), mats.primary);
      mid.rotation.set(Math.PI / 4, Math.PI / 4, 0);
      addCast(mid);
      poly.add(mid);
      dynamicParts.push({ obj: mid, speed: -0.32, axis: "y" });

      const core = new THREE.Mesh(new THREE.OctahedronGeometry(0.42, 0), mats.vermilion);
      addCast(core);
      poly.add(core);

      root.add(poly);
      dynamicParts.push({ obj: poly, speed: 0.24, axis: "y" });
      break;
    }

    case "spectral-torus":
    default: {
      const spec = new THREE.Group();
      spec.position.y = 1.02;
      const p = 2 + (seed % 2);
      const q = 3 + (seed % 3);
      const tk = new THREE.Mesh(new THREE.TorusKnotGeometry(0.66, 0.115, 170, 24, p, q), mats.secondary);
      addCast(tk);
      spec.add(tk);

      const halo = new THREE.Mesh(new THREE.TorusGeometry(1.05, 0.028, 16, 84), mats.vermilion);
      halo.rotation.x = Math.PI / 2;
      addCast(halo);
      spec.add(halo);

      for (let i = 0; i < 6; i++) {
        const a = (i / 6) * Math.PI * 2;
        const node = new THREE.Mesh(new THREE.SphereGeometry(0.068, 16, 14), i % 2 === 0 ? mats.vermilion : mats.primary);
        node.position.set(Math.cos(a) * 1.05, 0, Math.sin(a) * 1.05);
        addCast(node);
        spec.add(node);
      }
      root.add(spec);
      dynamicParts.push({ obj: spec, speed: 0.25, axis: "y" });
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
