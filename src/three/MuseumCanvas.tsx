import { useEffect, useRef, useState } from "react";
import * as THREE from "three";
import { OrbitControls } from "three/addons/controls/OrbitControls.js";
import { RoomEnvironment } from "three/addons/environments/RoomEnvironment.js";
import { ArrowsOutSimple, Cube, Pause, Play } from "@phosphor-icons/react";
import type { Exhibit } from "../types/exhibit";
import { buildSculpture } from "./sculptures";

interface MuseumCanvasProps {
  exhibit: Exhibit;
  className?: string;
  interactive?: boolean;
  snapshotMode?: boolean;
  onSnapshotReady?: (finish: (target: Exhibit) => Promise<void>) => void;
}

function disposeGroup(group: THREE.Object3D): void {
  group.traverse((obj) => {
    if (obj instanceof THREE.Mesh || obj instanceof THREE.LineSegments) {
      obj.geometry.dispose();
      const mats = Array.isArray(obj.material) ? obj.material : [obj.material];
      for (const m of mats) {
        m.dispose();
      }
    }
  });
}

export function MuseumCanvas({
  exhibit,
  className = "",
  interactive = true,
  snapshotMode = false,
  onSnapshotReady,
}: MuseumCanvasProps) {
  const hostRef = useRef<HTMLDivElement>(null);
  const [autoRotate, setAutoRotate] = useState(true);
  const [wireframe, setWireframe] = useState(false);

  const autoRotateRef = useRef(autoRotate);
  autoRotateRef.current = autoRotate;
  const resetCamRef = useRef<(() => void) | null>(null);
  const exhibitRef = useRef(exhibit);
  exhibitRef.current = exhibit;

  useEffect(() => {
    const container = hostRef.current;
    if (!container) return;

    const width = Math.max(container.clientWidth, 320);
    const height = Math.max(container.clientHeight, 260);

    const renderer = new THREE.WebGLRenderer({
      antialias: true,
      alpha: false,
      preserveDrawingBuffer: snapshotMode,
      powerPreference: "high-performance",
    });
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setSize(width, height);
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.08;
    renderer.shadowMap.enabled = true;
    renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    container.innerHTML = "";
    container.appendChild(renderer.domElement);

    const scene = new THREE.Scene();
    scene.background = new THREE.Color(0x0c1018);
    scene.fog = new THREE.FogExp2(0x0c1018, 0.065);

    const pmrem = new THREE.PMREMGenerator(renderer);
    const envTex = pmrem.fromScene(new RoomEnvironment(), 0.04).texture;
    scene.environment = envTex;

    const camera = new THREE.PerspectiveCamera(42, width / height, 0.1, 60);
    const defaultPos = new THREE.Vector3(2.85, 2.25, 3.35);
    const defaultTarget = new THREE.Vector3(0, 1.02, 0);
    camera.position.copy(defaultPos);

    const controls = new OrbitControls(camera, renderer.domElement);
    controls.enableDamping = true;
    controls.dampingFactor = 0.06;
    controls.enablePan = false;
    controls.minDistance = 2.0;
    controls.maxDistance = 7.5;
    controls.maxPolarAngle = Math.PI * 0.56;
    controls.target.copy(defaultTarget);
    controls.update();

    resetCamRef.current = () => {
      camera.position.copy(defaultPos);
      controls.target.copy(defaultTarget);
      controls.update();
    };

    // 3-light architectural museum gallery rig
    const hemi = new THREE.HemisphereLight(0xdbeafe, 0x0f172a, 0.75);
    scene.add(hemi);

    const key = new THREE.DirectionalLight(0xfff7ed, 2.4);
    key.position.set(4.5, 7.5, 4.2);
    key.castShadow = true;
    key.shadow.mapSize.set(1024, 1024);
    key.shadow.camera.near = 1;
    key.shadow.camera.far = 20;
    key.shadow.camera.left = -3;
    key.shadow.camera.right = 3;
    key.shadow.camera.top = 3;
    key.shadow.camera.bottom = -3;
    key.shadow.bias = -0.0005;
    scene.add(key);

    const rim = new THREE.DirectionalLight(0x60a5fa, 1.5);
    rim.position.set(-4.5, 3.2, -3.5);
    scene.add(rim);

    // Architectural exhibition plinth & floor
    const floor = new THREE.Mesh(
      new THREE.CircleGeometry(9, 64),
      new THREE.MeshStandardMaterial({ color: 0x0b0f17, roughness: 0.85, metalness: 0.1 })
    );
    floor.rotation.x = -Math.PI / 2;
    floor.position.y = -0.16;
    floor.receiveShadow = true;
    scene.add(floor);

    const plinth = new THREE.Mesh(
      new THREE.CylinderGeometry(1.36, 1.44, 0.16, 64),
      new THREE.MeshPhysicalMaterial({
        color: 0x131924,
        metalness: 0.55,
        roughness: 0.35,
        clearcoat: 0.45,
      })
    );
    plinth.position.y = -0.08;
    plinth.receiveShadow = true;
    scene.add(plinth);

    const plinthTrim = new THREE.Mesh(
      new THREE.TorusGeometry(1.37, 0.012, 12, 80),
      new THREE.MeshStandardMaterial({ color: 0x3b82f6, metalness: 0.75, roughness: 0.25 })
    );
    plinthTrim.rotation.x = Math.PI / 2;
    plinthTrim.position.y = 0.002;
    scene.add(plinthTrim);

    let activeSculpture = buildSculpture(exhibitRef.current, wireframe);
    scene.add(activeSculpture.group);

    if (snapshotMode && onSnapshotReady) {
      onSnapshotReady(async (target: Exhibit) => {
        scene.remove(activeSculpture.group);
        disposeGroup(activeSculpture.group);
        activeSculpture = buildSculpture(target, false);
        scene.add(activeSculpture.group);
        // Deterministic artistic pose per exhibit for crisp catalog photography
        const yaw = ((target.sculpture.seed % 100) / 100) * 0.7 - 0.35;
        activeSculpture.group.rotation.y = yaw;
        camera.position.copy(defaultPos);
        controls.target.copy(defaultTarget);
        controls.update();
        renderer.render(scene, camera);
        await new Promise<void>((res) => requestAnimationFrame(() => requestAnimationFrame(() => res())));
      });
    }

    const clock = new THREE.Clock();
    renderer.setAnimationLoop(() => {
      const dt = Math.min(clock.getDelta(), 0.05);
      const elapsed = clock.elapsedTime;
      if (!snapshotMode && autoRotateRef.current) {
        activeSculpture.update(elapsed, dt);
      }
      controls.update();
      renderer.render(scene, camera);
    });

    const ro = new ResizeObserver((entries) => {
      for (const entry of entries) {
        const w = Math.max(entry.contentRect.width, 100);
        const h = Math.max(entry.contentRect.height, 100);
        camera.aspect = w / h;
        camera.updateProjectionMatrix();
        renderer.setSize(w, h);
      }
    });
    ro.observe(container);

    return () => {
      ro.disconnect();
      renderer.setAnimationLoop(null);
      controls.dispose();
      disposeGroup(activeSculpture.group);
      disposeGroup(floor);
      disposeGroup(plinth);
      disposeGroup(plinthTrim);
      envTex.dispose();
      pmrem.dispose();
      renderer.dispose();
    };
  }, [exhibit.id, wireframe, snapshotMode]);

  return (
    <div className={`relative w-full h-full overflow-hidden rounded-[2px] border border-white/10 bg-[#0C1018] ${className}`}>
      <div ref={hostRef} className="w-full h-full cursor-grab active:cursor-grabbing" />
      {interactive && !snapshotMode && (
        <div className="pointer-events-none absolute inset-x-0 bottom-0 flex items-end justify-between gap-4 p-4 bg-gradient-to-t from-[#090B0F]/90 via-[#090B0F]/40 to-transparent">
          <p className="hidden sm:block max-w-md text-xs text-[#9AA4B4] leading-relaxed">
            {exhibit.sculpture.caption}
          </p>
          <div className="pointer-events-auto flex items-center gap-1.5 ml-auto">
            <button
              type="button"
              onClick={() => setAutoRotate((v) => !v)}
              aria-label={autoRotate ? "Pause sculpture rotation" : "Resume sculpture rotation"}
              className="inline-flex items-center gap-1.5 rounded-full border border-white/15 bg-[#10141C]/90 px-3 py-1.5 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors"
            >
              {autoRotate ? <Pause size={14} weight="bold" /> : <Play size={14} weight="bold" />}
              <span>{autoRotate ? "Pause" : "Orbit"}</span>
            </button>
            <button
              type="button"
              onClick={() => setWireframe((v) => !v)}
              aria-label="Toggle wireframe geometry"
              className={`inline-flex items-center gap-1.5 rounded-full border px-3 py-1.5 text-xs font-medium transition-colors ${
                wireframe
                  ? "border-[#3B82F6] bg-[#3B82F6]/20 text-[#F2F5FA]"
                  : "border-white/15 bg-[#10141C]/90 text-[#F2F5FA] hover:border-[#3B82F6]/60"
              }`}
            >
              <Cube size={14} weight="bold" />
              <span>Mesh</span>
            </button>
            <button
              type="button"
              onClick={() => resetCamRef.current?.()}
              aria-label="Reset camera view"
              className="inline-flex items-center gap-1.5 rounded-full border border-white/15 bg-[#10141C]/90 px-3 py-1.5 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors"
            >
              <ArrowsOutSimple size={14} weight="bold" />
              <span>Reset</span>
            </button>
          </div>
        </div>
      )}
    </div>
  );
}
